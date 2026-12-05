module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Pfaffelhuber, "Optimal strategies in
   the all-heads coin game", arXiv:2604.22991, https://arxiv.org/abs/2604.22991. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22991.AboveHalf
public import Papers.arxiv_2604_22991.PerturbationRecurrence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Heads Coin Game: Perturbation Limit, Shape Near `1/2`, and Local Extrema

This module formalizes Sections 4.4–4.5 and Section 5 of Peter Pfaffelhuber's *Optimal strategies
in the all-heads coin game*, establishing the existence, explicit series/product representation,
geometric convergence rate, and 20-digit rational certification of the limiting first-order
perturbation coefficient $L = \lim_{n \to \infty} c_n$, the first-order shape of
$n \mapsto w_{n, p}$ near $p = 1/2$, and exact rational non-perturbative local extrema for
$p \in \{0.42, 0.45, 0.49\}$.

## Main declarations

- `Papers.arxiv_2604_22991.belowLimit`, `Papers.arxiv_2604_22991.belowLimit_def`,
  `Papers.arxiv_2604_22991.tendsto_firstOrderCoeff`,
  `Papers.arxiv_2604_22991.belowLimit_bounds`, `Papers.arxiv_2604_22991.belowLimit_le_num`:
  existence and bounds $27 / 16 \le L \le c_5 = 3555 / 2048$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_iter`,
  `Papers.arxiv_2604_22991.linearRecA_isBigO`, `Papers.arxiv_2604_22991.linearRecB_isBigO`,
  `Papers.arxiv_2604_22991.multipliable_one_sub_linearRecB`,
  `Papers.arxiv_2604_22991.summable_belowLimit_series`,
  `Papers.arxiv_2604_22991.belowLimit_eq_formula`,
  `Papers.arxiv_2604_22991.belowLimit_prod_geometric_rate`,
  `Papers.arxiv_2604_22991.belowLimit_series_geometric_rate`: explicit formula and geometric
  convergence rate for $L$.
- `Papers.arxiv_2604_22991.belowLimit_approx`: 20-digit rational certification
  $1.70347176087173673645 < L < 1.70347176087173673646$.
- `Papers.arxiv_2604_22991.optWinProb_gap_first_order`,
  `Papers.arxiv_2604_22991.optWinProb_local_min_at_five`,
  `Papers.arxiv_2604_22991.optWinProb_unique_min_on_Icc`,
  `Papers.arxiv_2604_22991.optWinProb_eventually_increasing_first_order`,
  `Papers.arxiv_2604_22991.optWinProb_no_first_order_local_max`: first-order shape of
  $n \mapsto w_{n, p}$ near $p = 1/2$.
- `Papers.arxiv_2604_22991.optWinProb_local_max_at_nine_p42`,
  `Papers.arxiv_2604_22991.optWinProb_local_max_at_fifteen_p45`,
  `Papers.arxiv_2604_22991.optWinProb_local_min_at_five_p49`: exact rational verification of
  non-perturbative local extrema.

## Source correspondence

- `manuscript.tex` (`arXiv:2604.22991`):
  - Section 4.4: `\label{cor:L-exists}`, `\label{thm:limit}`.
  - Section 4.5: `\label{cor:shape}` and Remark on non-perturbative local maxima.
  - Section 5: Tables `\label{tab:w-values}` and `\label{tab:extrema}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_22991

public section

open Filter Finset Asymptotics
open scoped Topology

/-! ### Existence and bounds of the limit `L` -/

/-- Limiting first-order perturbation coefficient $L = \lim_{n \to \infty} c_n$, defined as the
infimum of the tail sequence $(c_{m+5})_{m \ge 0}$. -/
@[expose] noncomputable def belowLimit : ℝ :=
  ⨅ m : ℕ, firstOrderCoeff (m + 5)

/-- Definitional unfolding of `belowLimit`. -/
theorem belowLimit_def : belowLimit = ⨅ m : ℕ, firstOrderCoeff (m + 5) :=
  rfl

private lemma antitone_firstOrderCoeff_tail :
    Antitone (fun m : ℕ => firstOrderCoeff (m + 5)) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (firstOrderCoeff_strictAnti (by omega) (by omega)).le

private lemma bddBelow_firstOrderCoeff_tail :
    BddBelow (Set.range (fun m : ℕ => firstOrderCoeff (m + 5))) := by
  refine ⟨27 / 16, ?_⟩
  rintro y ⟨m, rfl⟩
  exact firstOrderCoeff_ge (by omega)

/-- The sequence `firstOrderCoeff n` converges to `belowLimit` as `n → ∞`. -/
theorem tendsto_firstOrderCoeff :
    Filter.Tendsto firstOrderCoeff Filter.atTop (nhds belowLimit) := by
  rw [← tendsto_add_atTop_iff_nat 5, belowLimit_def]
  exact tendsto_atTop_ciInf antitone_firstOrderCoeff_tail bddBelow_firstOrderCoeff_tail

/-- Uniform bounds on the limit: `27 / 16 ≤ belowLimit ≤ firstOrderCoeff 5`. -/
theorem belowLimit_bounds : (27 / 16 : ℝ) ≤ belowLimit ∧ belowLimit ≤ firstOrderCoeff 5 := by
  rw [belowLimit_def]
  refine ⟨le_ciInf fun m => firstOrderCoeff_ge (by omega), ?_⟩
  simpa only [zero_add] using ciInf_le bddBelow_firstOrderCoeff_tail 0

/-- Rational upper bound on the limit: `belowLimit ≤ 3555 / 2048`. -/
theorem belowLimit_le_num : belowLimit ≤ 3555 / 2048 := by
  linarith [belowLimit_bounds.2, firstOrderCoeff_five]

/-! ### Explicit formula, `O(n^3 / 2^n)` decay, and geometric convergence rate -/

/-- Closed-form iteration of the non-autonomous linear recurrence for `firstOrderCoeff` from
`n₀ - 1` up to `n` when `7 ≤ n₀`. -/
theorem firstOrderCoeff_iter {n₀ : ℕ} (hn₀ : 7 ≤ n₀) (n : ℕ) (hn : n₀ - 1 ≤ n) :
    firstOrderCoeff n =
      firstOrderCoeff (n₀ - 1) * (∏ m ∈ Finset.Icc n₀ n, (1 - linearRecB m)) +
        ∑ k ∈ Finset.Icc n₀ n, linearRecA k * (∏ m ∈ Finset.Icc (k + 1) n, (1 - linearRecB m)) :=
  linearRecurrence_iter (by omega : 1 ≤ n₀) (fun m hm => firstOrderCoeff_linear_rec (by omega)) n hn

private lemma nat_le_cube (n : ℕ) : n ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n _ => nlinarith

private lemma choose_two_le_sq (n : ℕ) : Nat.choose n 2 ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith

private lemma choose_three_le_cube (n : ℕ) : Nat.choose n 3 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      have h2 := choose_two_le_sq n
      nlinarith

private lemma linearRecB_le_five_mul {n : ℕ} (hn : 1 ≤ n) :
    linearRecB n ≤ 5 * ((n : ℝ) ^ 3 / 2 ^ n) := by
  rw [linearRecB_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    exact_mod_cast h1
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast nat_le_cube n
  have hc2 : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h := (choose_two_le_sq n).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 3))
    exact_mod_cast h
  have hc3 : (Nat.choose n 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast choose_three_le_cube n
  have hnum : 2 + (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
    linarith
  have hden : (0 : ℝ) < 2 ^ n := by positivity
  calc
    (2 + (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ)) / 2 ^ n
      ≤ (5 * (n : ℝ) ^ 3) / 2 ^ n := div_le_div_of_nonneg_right hnum hden.le
    _ = 5 * ((n : ℝ) ^ 3 / 2 ^ n) := by ring

private lemma linearRecA_le_seven_mul {n : ℕ} (hn : 1 ≤ n) :
    linearRecA n ≤ 7 * ((n : ℝ) ^ 3 / 2 ^ n) := by
  rw [linearRecA_def, firstOrderCoeff_one, firstOrderCoeff_two, firstOrderCoeff_three]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2m : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have hdiv : ((m + 1 : ℕ) : ℝ) / 2 ^ m = 2 * ((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1) := by
    rw [h2m]
    ring
  have hn_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast nat_le_cube (m + 1)
  have hc2 : (Nat.choose (m + 1) 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
    have h := (choose_two_le_sq (m + 1)).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 3))
    exact_mod_cast h
  have hc3 : (Nat.choose (m + 1) 3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast choose_three_le_cube (m + 1)
  have hnum :
      2 * ((m + 1 : ℕ) : ℝ) +
        (((m + 1 : ℕ) : ℝ) * 1 + (Nat.choose (m + 1) 2 : ℝ) * (3 / 2) +
          (Nat.choose (m + 1) 3 : ℝ) * (27 / 16)) ≤
        7 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
    linarith
  have hden : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hadd :
      2 * ((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1) +
        (((m + 1 : ℕ) : ℝ) * 1 + (Nat.choose (m + 1) 2 : ℝ) * (3 / 2) +
          (Nat.choose (m + 1) 3 : ℝ) * (27 / 16)) / 2 ^ (m + 1) =
        (2 * ((m + 1 : ℕ) : ℝ) +
          (((m + 1 : ℕ) : ℝ) * 1 + (Nat.choose (m + 1) 2 : ℝ) * (3 / 2) +
            (Nat.choose (m + 1) 3 : ℝ) * (27 / 16))) / 2 ^ (m + 1) := by
    ring
  calc
    ((m + 1 : ℕ) : ℝ) / 2 ^ m +
        (((m + 1 : ℕ) : ℝ) * 1 + (Nat.choose (m + 1) 2 : ℝ) * (3 / 2) +
          (Nat.choose (m + 1) 3 : ℝ) * (27 / 16)) / 2 ^ (m + 1)
      = (2 * ((m + 1 : ℕ) : ℝ) +
          (((m + 1 : ℕ) : ℝ) * 1 + (Nat.choose (m + 1) 2 : ℝ) * (3 / 2) +
            (Nat.choose (m + 1) 3 : ℝ) * (27 / 16))) / 2 ^ (m + 1) := by
          rw [hdiv, hadd]
    _ ≤ (7 * ((m + 1 : ℕ) : ℝ) ^ 3) / 2 ^ (m + 1) :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = 7 * (((m + 1 : ℕ) : ℝ) ^ 3 / 2 ^ (m + 1)) := by ring

/-- The inhomogeneity `linearRecA n` is `O(n^3 / 2^n)` as `n → ∞`. -/
theorem linearRecA_isBigO :
    linearRecA =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 3 / 2 ^ n) := by
  refine IsBigO.of_bound 7 ?_
  rw [eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (linearRecA_nonneg n),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact linearRecA_le_seven_mul hn

/-- The damping coefficient `linearRecB n` is `O(n^3 / 2^n)` as `n → ∞`. -/
theorem linearRecB_isBigO :
    linearRecB =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 3 / 2 ^ n) := by
  refine IsBigO.of_bound 5 ?_
  rw [eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (linearRecB_pos n),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact linearRecB_le_five_mul hn

private lemma bernoulli_one_add_mul_le {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    1 + (k : ℝ) * ε ≤ (1 + ε) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1ε : 0 ≤ 1 + ε := by linarith
      have hmul : (1 + ε) * (1 + (k : ℝ) * ε) ≤ (1 + ε) * (1 + ε) ^ k :=
        mul_le_mul_of_nonneg_left ih h1ε
      have hextra : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
      have hid : (1 + ε) * (1 + (k : ℝ) * ε) = 1 + ((k + 1 : ℕ) : ℝ) * ε + (k : ℝ) * ε ^ 2 := by
        push_cast
        ring
      rw [pow_succ']
      linarith

private lemma cube_div_two_pow_le_geom {r : ℝ} (hr : 1 / 2 < r) :
    ∃ M ≥ 0, ∀ m : ℕ, (m : ℝ) ^ 3 / 2 ^ m ≤ M * r ^ m := by
  set ε : ℝ := 2 * r - 1
  have hε : 0 < ε := by linarith
  have h1ε : 1 ≤ 1 + ε := by linarith
  have h2r : 1 + ε = 2 * r := by ring
  refine ⟨max 8 (125 / ε ^ 3), le_max_of_le_left (by norm_num), fun m => ?_⟩
  have hpow_le : (m : ℝ) ^ 3 ≤ max 8 (125 / ε ^ 3) * (1 + ε) ^ m := by
    set q : ℕ := m / 3
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · have hm2 : m ≤ 2 := by omega
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hmr : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      have hcube : (m : ℝ) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hm0 hmr 3
      have hpow1 : 1 ≤ (1 + ε) ^ m := one_le_pow₀ h1ε
      have h8 : 8 ≤ max 8 (125 / ε ^ 3) := le_max_left 8 (125 / ε ^ 3)
      calc
        (m : ℝ) ^ 3 ≤ 8 * 1 := by linarith
        _ ≤ max 8 (125 / ε ^ 3) * (1 + ε) ^ m :=
            mul_le_mul h8 hpow1 zero_le_one (le_trans (by norm_num) h8)
    · have hm5q : m ≤ 5 * q := by omega
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hmr : (m : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hm5q
      have hcube : (m : ℝ) ^ 3 ≤ 125 * (q : ℝ) ^ 3 := by
        calc
          (m : ℝ) ^ 3 ≤ (5 * (q : ℝ)) ^ 3 := pow_le_pow_left₀ hm0 hmr 3
          _ = 125 * (q : ℝ) ^ 3 := by ring
      have hbern : (q : ℝ) * ε ≤ (1 + ε) ^ q := by
        linarith [bernoulli_one_add_mul_le hε.le q]
      have hbern_cube : ((q : ℝ) * ε) ^ 3 ≤ ((1 + ε) ^ q) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hbern 3
      have hpow_mono : (1 + ε) ^ (3 * q) ≤ (1 + ε) ^ m :=
        pow_le_pow_right₀ h1ε (by omega : 3 * q ≤ m)
      have hq_pow : (q : ℝ) ^ 3 * ε ^ 3 ≤ (1 + ε) ^ m := by
        calc
          (q : ℝ) ^ 3 * ε ^ 3 = ((q : ℝ) * ε) ^ 3 := by ring
          _ ≤ ((1 + ε) ^ q) ^ 3 := hbern_cube
          _ = (1 + ε) ^ (3 * q) := by rw [← pow_mul, mul_comm q 3]
          _ ≤ (1 + ε) ^ m := hpow_mono
      have hε3 : 0 < ε ^ 3 := by positivity
      have hdiv : (q : ℝ) ^ 3 ≤ (1 + ε) ^ m / ε ^ 3 := (le_div_iff₀ hε3).mpr hq_pow
      have hM : 125 / ε ^ 3 ≤ max 8 (125 / ε ^ 3) := le_max_right 8 (125 / ε ^ 3)
      calc
        (m : ℝ) ^ 3 ≤ 125 * (q : ℝ) ^ 3 := hcube
        _ ≤ 125 * ((1 + ε) ^ m / ε ^ 3) := by linarith
        _ = (125 / ε ^ 3) * (1 + ε) ^ m := by ring
        _ ≤ max 8 (125 / ε ^ 3) * (1 + ε) ^ m :=
            mul_le_mul_of_nonneg_right hM (by positivity)
  rw [h2r, mul_pow] at hpow_le
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc
    (m : ℝ) ^ 3 / 2 ^ m
      ≤ (max 8 (125 / ε ^ 3) * (2 ^ m * r ^ m)) / 2 ^ m :=
        div_le_div_of_nonneg_right hpow_le h2m.le
    _ = max 8 (125 / ε ^ 3) * r ^ m := by field_simp

private lemma summable_linearRecB_tail (n₀ : ℕ) :
    Summable (fun m : ℕ => linearRecB (n₀ + m)) := by
  obtain ⟨M, _, hM⟩ := cube_div_two_pow_le_geom (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  let C : ℝ := max 2 (5 * M) * (3 / 4 : ℝ) ^ n₀
  have hgeom : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun m => (linearRecB_pos _).le) (fun m => ?_)
    (hgeom.mul_left C)
  rcases Nat.eq_zero_or_pos (n₀ + m) with h0 | hpos
  · rw [h0, linearRecB_def]
    have h2 : (2 + ((0 : ℕ) : ℝ) + (Nat.choose 0 2 : ℝ) + (Nat.choose 0 3 : ℝ)) / 2 ^ 0 = 2 := by
      norm_num
    rw [h2]
    have h0n : n₀ = 0 := by omega
    have h0m : m = 0 := by omega
    subst h0n h0m
    dsimp only [C]
    simp
  · calc
      linearRecB (n₀ + m)
        ≤ 5 * (((n₀ + m : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + m)) := linearRecB_le_five_mul hpos
      _ ≤ 5 * (M * (3 / 4 : ℝ) ^ (n₀ + m)) := by linarith [hM (n₀ + m)]
      _ = (5 * M) * (3 / 4 : ℝ) ^ (n₀ + m) := by ring
      _ ≤ max 2 (5 * M) * (3 / 4 : ℝ) ^ (n₀ + m) :=
          mul_le_mul_of_nonneg_right (le_max_right 2 (5 * M)) (by positivity)
      _ = C * (3 / 4 : ℝ) ^ m := by
          dsimp only [C]
          rw [pow_add]
          ring

private lemma summable_abs_linearRecA_tail (n₀ : ℕ) :
    Summable (fun k : ℕ => |linearRecA (n₀ + k)|) := by
  obtain ⟨M, _, hM⟩ := cube_div_two_pow_le_geom (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  let C : ℝ := 7 * M * (3 / 4 : ℝ) ^ n₀
  have hgeom : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hgeom.mul_left C)
  rw [abs_of_nonneg (linearRecA_nonneg _)]
  rcases Nat.eq_zero_or_pos (n₀ + k) with h0 | hpos
  · rw [h0, linearRecA_def]
    have h0val :
        ((0 : ℕ) : ℝ) / 2 ^ (0 - 1) +
          (((0 : ℕ) : ℝ) * firstOrderCoeff 1 + (Nat.choose 0 2 : ℝ) * firstOrderCoeff 2 +
            (Nat.choose 0 3 : ℝ) * firstOrderCoeff 3) / 2 ^ 0 = 0 := by
      norm_num
    rw [h0val]
    positivity
  · calc
      linearRecA (n₀ + k)
        ≤ 7 * (((n₀ + k : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + k)) := linearRecA_le_seven_mul hpos
      _ ≤ 7 * (M * (3 / 4 : ℝ) ^ (n₀ + k)) := by linarith [hM (n₀ + k)]
      _ = C * (3 / 4 : ℝ) ^ k := by
          dsimp only [C]
          rw [pow_add]
          ring

/-- For `n₀ ≥ 7`, the infinite product `∏' m, (1 - linearRecB (n₀ + m))` converges and is
strictly positive. -/
theorem multipliable_one_sub_linearRecB {n₀ : ℕ} (hn₀ : 7 ≤ n₀) :
    Multipliable (fun m : ℕ => 1 - linearRecB (n₀ + m)) ∧
      0 < ∏' m : ℕ, (1 - linearRecB (n₀ + m)) := by
  have h := multipliable_one_sub_of_summable
    (fun m => (linearRecB_pos (n₀ + m)).le)
    (fun m => linearRecB_lt_one (by omega))
    (summable_linearRecB_tail n₀)
  exact ⟨h.1, h.2.1⟩

/-- For `n₀ ≥ 7`, the infinite series in the explicit formula for `belowLimit` is summable. -/
theorem summable_belowLimit_series {n₀ : ℕ} (hn₀ : 7 ≤ n₀) :
    Summable (fun k : ℕ => linearRecA (n₀ + k) * ∏' m : ℕ, (1 - linearRecB (n₀ + k + 1 + m))) :=
  (tendsto_linear_recurrence (by omega : 1 ≤ n₀)
    (fun n hn => firstOrderCoeff_linear_rec (by omega))
    (fun m _ => (linearRecB_pos m).le)
    (fun m hm => linearRecB_lt_one (by omega))
    (summable_linearRecB_tail n₀)
    (summable_abs_linearRecA_tail n₀)).1

/-- Explicit infinite-product and infinite-series formula for `belowLimit` starting at any
`n₀ ≥ 7`. -/
theorem belowLimit_eq_formula {n₀ : ℕ} (hn₀ : 7 ≤ n₀) :
    belowLimit =
      firstOrderCoeff (n₀ - 1) * (∏' m : ℕ, (1 - linearRecB (n₀ + m))) +
        ∑' k : ℕ, linearRecA (n₀ + k) * ∏' m : ℕ, (1 - linearRecB (n₀ + k + 1 + m)) := by
  have htend := (tendsto_linear_recurrence (by omega : 1 ≤ n₀)
    (fun n hn => firstOrderCoeff_linear_rec (by omega))
    (fun m _ => (linearRecB_pos m).le)
    (fun m hm => linearRecB_lt_one (by omega))
    (summable_linearRecB_tail n₀)
    (summable_abs_linearRecA_tail n₀)).2
  exact tendsto_nhds_unique tendsto_firstOrderCoeff htend

/-- The finite partial products in the formula for `belowLimit` converge at geometric rate
`O(r^N)` for every `r ∈ (1/2, 1)`. -/
theorem belowLimit_prod_geometric_rate {n₀ : ℕ} (hn₀ : 7 ≤ n₀) {r : ℝ}
    (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    (fun N : ℕ =>
      (∏ m ∈ Finset.range N, (1 - linearRecB (n₀ + m))) -
        ∏' m : ℕ, (1 - linearRecB (n₀ + m))) =O[Filter.atTop] (fun N : ℕ => r ^ N) := by
  obtain ⟨M, hM0, hM⟩ := cube_div_two_pow_le_geom hr0
  let C : ℝ := 7 * M * r ^ n₀
  have hA : ∀ k, |linearRecA (n₀ + k)| ≤ C * r ^ k := by
    intro k
    rw [abs_of_nonneg (linearRecA_nonneg _)]
    calc
      linearRecA (n₀ + k)
        ≤ 7 * (((n₀ + k : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + k)) := linearRecA_le_seven_mul (by omega)
      _ ≤ 7 * (M * r ^ (n₀ + k)) := by linarith [hM (n₀ + k)]
      _ = C * r ^ k := by
          dsimp only [C]
          rw [pow_add]
          ring
  have hB1 : ∀ k, linearRecB (n₀ + k) ≤ C * r ^ k := by
    intro k
    calc
      linearRecB (n₀ + k)
        ≤ 5 * (((n₀ + k : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + k)) := linearRecB_le_five_mul (by omega)
      _ ≤ 5 * (M * r ^ (n₀ + k)) := by linarith [hM (n₀ + k)]
      _ ≤ 7 * (M * r ^ (n₀ + k)) := by
          have hnonneg : 0 ≤ M * r ^ (n₀ + k) := mul_nonneg hM0 (pow_nonneg (by linarith) _)
          linarith
      _ = C * r ^ k := by
          dsimp only [C]
          rw [pow_add]
          ring
  exact (linear_recurrence_geometric_rate (by linarith : 0 ≤ r) hr1 hA
    (fun k => (linearRecB_pos _).le) hB1).1

/-- The finite partial sums in the formula for `belowLimit` converge at geometric rate
`O(r^N)` for every `r ∈ (1/2, 1)`. -/
theorem belowLimit_series_geometric_rate {n₀ : ℕ} (hn₀ : 7 ≤ n₀) {r : ℝ}
    (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    (fun N : ℕ =>
      (∑ k ∈ Finset.range N,
        linearRecA (n₀ + k) * ∏' m : ℕ, (1 - linearRecB (n₀ + k + 1 + m))) -
      ∑' k : ℕ, linearRecA (n₀ + k) * ∏' m : ℕ, (1 - linearRecB (n₀ + k + 1 + m)))
      =O[Filter.atTop] (fun N : ℕ => r ^ N) := by
  obtain ⟨M, hM0, hM⟩ := cube_div_two_pow_le_geom hr0
  let C : ℝ := 7 * M * r ^ n₀
  have hA : ∀ k, |linearRecA (n₀ + k)| ≤ C * r ^ k := by
    intro k
    rw [abs_of_nonneg (linearRecA_nonneg _)]
    calc
      linearRecA (n₀ + k)
        ≤ 7 * (((n₀ + k : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + k)) := linearRecA_le_seven_mul (by omega)
      _ ≤ 7 * (M * r ^ (n₀ + k)) := by linarith [hM (n₀ + k)]
      _ = C * r ^ k := by
          dsimp only [C]
          rw [pow_add]
          ring
  have hB1 : ∀ k, linearRecB (n₀ + k) ≤ C * r ^ k := by
    intro k
    calc
      linearRecB (n₀ + k)
        ≤ 5 * (((n₀ + k : ℕ) : ℝ) ^ 3 / 2 ^ (n₀ + k)) := linearRecB_le_five_mul (by omega)
      _ ≤ 5 * (M * r ^ (n₀ + k)) := by linarith [hM (n₀ + k)]
      _ ≤ 7 * (M * r ^ (n₀ + k)) := by
          have hnonneg : 0 ≤ M * r ^ (n₀ + k) := mul_nonneg hM0 (pow_nonneg (by linarith) _)
          linarith
      _ = C * r ^ k := by
          dsimp only [C]
          rw [pow_add]
          ring
  exact (linear_recurrence_geometric_rate (by linarith : 0 ≤ r) hr1 hA
    (fun k => (linearRecB_pos _).le) hB1).2

/-! ### 20-digit rational certification of `belowLimit` -/

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n _ =>
      rw [Nat.add_sub_cancel]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩

private lemma six_dvd_succ_mul (m : ℕ) : 6 ∣ (m + 2) * (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨k, hk⟩ := two_dvd_mul_pred (m + 2)
      rw [show m + 2 - 1 = m + 1 by omega] at hk
      have hid : (m + 3) * (m + 2) * (m + 1) = (m + 2) * (m + 1) * m + 3 * ((m + 2) * (m + 1)) := by
        ring
      have h3 : 6 ∣ 3 * ((m + 2) * (m + 1)) := ⟨k, by rw [hk]; ring⟩
      rw [hid]
      exact dvd_add ih h3

private lemma six_dvd_mul_pred (n : ℕ) : 6 ∣ n * (n - 1) * (n - 2) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · exact six_dvd_succ_mul m

private def choose2Nat (n : ℕ) : ℕ := n * (n - 1) / 2
private def choose3Nat (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6

private lemma choose2Nat_mul_two_real (n : ℕ) :
    (choose2Nat n : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  have hmul : choose2Nat n * 2 = n * (n - 1) := Nat.div_mul_cancel (two_dvd_mul_pred n)
  have hcast : ((choose2Nat n * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
  cases n with
  | zero => simp at hcast ⊢; linarith
  | succ m =>
      rw [Nat.add_sub_cancel] at hcast
      push_cast at hcast ⊢
      linarith

private lemma choose2Nat_real (n : ℕ) : (choose2Nat n : ℝ) = (Nat.choose n 2 : ℝ) := by
  induction n with
  | zero => simp [choose2Nat]
  | succ n ih =>
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, ← ih]
      have h1 := choose2Nat_mul_two_real (n + 1)
      have h0 := choose2Nat_mul_two_real n
      push_cast at h1 h0 ⊢
      linarith

private lemma choose3Nat_mul_six_real (n : ℕ) :
    (choose3Nat n : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hmul : choose3Nat n * 6 = n * (n - 1) * (n - 2) :=
    Nat.div_mul_cancel (six_dvd_mul_pred n)
  have hcast : ((choose3Nat n * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast hmul
  cases n with
  | zero => simp at hcast ⊢; linarith
  | succ m =>
      cases m with
      | zero => simp at hcast ⊢; linarith
      | succ r =>
          rw [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 + 1 - 2 = r by omega] at hcast
          push_cast at hcast ⊢
          linarith

private lemma choose3Nat_real (n : ℕ) : (choose3Nat n : ℝ) = (Nat.choose n 3 : ℝ) := by
  induction n with
  | zero => simp [choose3Nat]
  | succ n ih =>
      rw [Nat.choose_succ_succ n 2, Nat.cast_add, ← choose2Nat_real n, ← ih]
      have h31 := choose3Nat_mul_six_real (n + 1)
      have h30 := choose3Nat_mul_six_real n
      have h20 := choose2Nat_mul_two_real n
      push_cast at h31 h30 h20 ⊢
      linarith

private def numA (n : ℕ) : ℕ :=
  48 * n + 24 * choose2Nat n + 27 * choose3Nat n

private def numB (n : ℕ) : ℕ :=
  2 + n + choose2Nat n + choose3Nat n

private lemma numA_real {n : ℕ} (hn : 1 ≤ n) :
    (numA n : ℝ) / 2 ^ (n + 4) = linearRecA n := by
  rw [linearRecA_def, firstOrderCoeff_one, firstOrderCoeff_two, firstOrderCoeff_three,
    ← choose2Nat_real, ← choose3Nat_real]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, numA]
  push_cast
  have h2m : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h2m4 : (2 : ℝ) ^ (m + 1 + 4) = 16 * 2 ^ (m + 1) := by ring
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [h2m4, h2m]
  field_simp
  ring

private lemma numB_real (n : ℕ) :
    (numB n : ℝ) / 2 ^ n = linearRecB n := by
  rw [linearRecB_def, ← choose2Nat_real, ← choose3Nat_real, numB]
  push_cast
  rfl

private lemma int_ediv_bounds (a : ℤ) {d : ℤ} (hd : 0 < d) :
    ((a / d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) ∧ (a : ℝ) / (d : ℝ) ≤ ((a / d + 1 : ℤ) : ℝ) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hdiv_mod : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hmod0 : 0 ≤ a % d := Int.emod_nonneg a hd_ne
  have hmod_lt : a % d < d := Int.emod_lt_of_pos a hd
  have hle1 : d * (a / d) ≤ a := by linarith
  have hle2 : a ≤ d * (a / d + 1) := by linarith
  have hreal1 : (d : ℝ) * ((a / d : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle1
  have hreal2 : (a : ℝ) ≤ (d : ℝ) * ((a / d + 1 : ℤ) : ℝ) := by exact_mod_cast hle2
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact ⟨(le_div_iff₀ hd_real).mpr (by linarith), (div_le_iff₀ hd_real).mpr (by linarith)⟩

private def p100 : ℤ := 2 ^ 100

private def stepRecFast (n : ℕ) (pow2n : ℤ) (iv : ℤ × ℤ) : ℤ × ℤ :=
  let aTerm : ℤ := ((numA n : ℤ) * p100) / (16 * pow2n)
  let w : ℤ := pow2n - (numB n : ℤ)
  let bLo : ℤ := (w * iv.1) / pow2n
  let bHi : ℤ := (w * iv.2) / pow2n + 1
  (aTerm + bLo, aTerm + 1 + bHi)

private def cIntervalLoop : ℕ → ℕ → ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, _, _, iv => iv
  | k + 1, n, pow2n, iv => cIntervalLoop k (n + 1) (2 * pow2n) (stepRecFast n pow2n iv)

private lemma stepRecFast_sound {n : ℕ} (hn : 7 ≤ n) {pow2n : ℤ} (hpow : (pow2n : ℝ) = 2 ^ n)
    {iv : ℤ × ℤ} {x : ℝ} (hlo : (iv.1 : ℝ) / 2 ^ 100 ≤ x) (hhi : x ≤ (iv.2 : ℝ) / 2 ^ 100) :
    ((stepRecFast n pow2n iv).1 : ℝ) / 2 ^ 100 ≤ linearRecA n + (1 - linearRecB n) * x ∧
      linearRecA n + (1 - linearRecB n) * x ≤ ((stepRecFast n pow2n iv).2 : ℝ) / 2 ^ 100 := by
  dsimp only [stepRecFast, p100]
  have hB_lt : linearRecB n < 1 := linearRecB_lt_one hn
  rw [← numB_real n] at hB_lt
  have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hnumB_lt : (numB n : ℝ) < 2 ^ n := (div_lt_one h2n_pos).mp hB_lt
  have hw_nonneg : (0 : ℤ) ≤ pow2n - (numB n : ℤ) := by
    have hlt_int : ((numB n : ℤ) : ℝ) < (pow2n : ℝ) := by
      rw [hpow]
      exact_mod_cast hnumB_lt
    have hlt_z : (numB n : ℤ) < pow2n := Int.cast_lt.mp hlt_int
    omega
  have hw_real : (0 : ℝ) ≤ (pow2n : ℝ) - (numB n : ℝ) := by
    rw [hpow]
    linarith
  have hpow_pos : (0 : ℤ) < pow2n := by
    have hlt_int : ((0 : ℤ) : ℝ) < (pow2n : ℝ) := by
      push_cast
      rw [hpow]
      exact h2n_pos
    exact Int.cast_lt.mp hlt_int
  have hP_pos : (0 : ℝ) < 2 ^ 100 := by positivity
  have hx_lo : (iv.1 : ℝ) ≤ x * 2 ^ 100 := (div_le_iff₀ hP_pos).mp hlo
  have hx_hi : x * 2 ^ 100 ≤ (iv.2 : ℝ) := (le_div_iff₀ hP_pos).mp hhi
  have hwx_lo :
      (((pow2n - (numB n : ℤ)) * iv.1 : ℤ) : ℝ) ≤
        ((pow2n : ℝ) - (numB n : ℝ)) * (x * 2 ^ 100) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hx_lo hw_real
  have hwx_hi :
      ((pow2n : ℝ) - (numB n : ℝ)) * (x * 2 ^ 100) ≤
        (((pow2n - (numB n : ℤ)) * iv.2 : ℤ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hx_hi hw_real
  have ha_bounds := int_ediv_bounds ((numA n : ℤ) * 2 ^ 100) (by omega : (0 : ℤ) < 16 * pow2n)
  have hb_lo_bounds := int_ediv_bounds ((pow2n - (numB n : ℤ)) * iv.1) hpow_pos
  have hb_hi_bounds := int_ediv_bounds ((pow2n - (numB n : ℤ)) * iv.2) hpow_pos
  have hA_eq :
      (((numA n : ℤ) * 2 ^ 100 : ℤ) : ℝ) / ((16 * pow2n : ℤ) : ℝ) = linearRecA n * 2 ^ 100 := by
    push_cast
    rw [hpow, ← numA_real (by omega), show (2 : ℝ) ^ (n + 4) = 16 * 2 ^ n by ring]
    ring
  have hB_eq :
      (((pow2n : ℝ) - (numB n : ℝ)) * (x * 2 ^ 100)) / (pow2n : ℝ) =
        (1 - linearRecB n) * x * 2 ^ 100 := by
    rw [hpow, ← numB_real n]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hpow_r_pos : (0 : ℝ) < (pow2n : ℝ) := by
    rw [hpow]
    exact h2n_pos
  have hdiv_lo :
      (((pow2n - (numB n : ℤ)) * iv.1 : ℤ) : ℝ) / (pow2n : ℝ) ≤
        (((pow2n : ℝ) - (numB n : ℝ)) * (x * 2 ^ 100)) / (pow2n : ℝ) :=
    div_le_div_of_nonneg_right hwx_lo hpow_r_pos.le
  have hdiv_hi :
      (((pow2n : ℝ) - (numB n : ℝ)) * (x * 2 ^ 100)) / (pow2n : ℝ) ≤
        (((pow2n - (numB n : ℤ)) * iv.2 : ℤ) : ℝ) / (pow2n : ℝ) :=
    div_le_div_of_nonneg_right hwx_hi hpow_r_pos.le
  push_cast at ha_bounds hb_lo_bounds hb_hi_bounds hA_eq hdiv_lo hdiv_hi
  refine ⟨(div_le_iff₀ hP_pos).mpr ?_, (le_div_iff₀ hP_pos).mpr ?_⟩
  · push_cast
    linarith [ha_bounds.1, hb_lo_bounds.1]
  · push_cast
    linarith [ha_bounds.2, hb_hi_bounds.2]

private lemma cIntervalLoop_sound (k n : ℕ) (hn : 7 ≤ n) (pow2n : ℤ) (hpow : (pow2n : ℝ) = 2 ^ n)
    (iv : ℤ × ℤ)
    (hlo : (iv.1 : ℝ) / 2 ^ 100 ≤ firstOrderCoeff (n - 1))
    (hhi : firstOrderCoeff (n - 1) ≤ (iv.2 : ℝ) / 2 ^ 100) :
    ((cIntervalLoop k n pow2n iv).1 : ℝ) / 2 ^ 100 ≤ firstOrderCoeff (n + k - 1) ∧
      firstOrderCoeff (n + k - 1) ≤ ((cIntervalLoop k n pow2n iv).2 : ℝ) / 2 ^ 100 := by
  induction k generalizing n pow2n iv with
  | zero =>
      simpa [cIntervalLoop] using ⟨hlo, hhi⟩
  | succ k ih =>
      rw [cIntervalLoop]
      have hstep := stepRecFast_sound hn hpow hlo hhi
      rw [← firstOrderCoeff_linear_rec hn] at hstep
      have hpow' : ((2 * pow2n : ℤ) : ℝ) = 2 ^ (n + 1) := by
        push_cast
        rw [hpow, pow_succ]
        ring
      have h1 : ((stepRecFast n pow2n iv).1 : ℝ) / 2 ^ 100 ≤ firstOrderCoeff ((n + 1) - 1) := by
        simpa only [Nat.add_sub_cancel] using hstep.1
      have h2 : firstOrderCoeff ((n + 1) - 1) ≤ ((stepRecFast n pow2n iv).2 : ℝ) / 2 ^ 100 := by
        simpa only [Nat.add_sub_cancel] using hstep.2
      have ih' := ih (n + 1) (by omega) (2 * pow2n) hpow' (stepRecFast n pow2n iv) h1 h2
      simpa only [show n + 1 + k - 1 = n + (k + 1) - 1 by omega] using ih'

private lemma cIntervalLoop_add (a b n : ℕ) (pow2n : ℤ) (iv : ℤ × ℤ) :
    cIntervalLoop (a + b) n pow2n iv =
      cIntervalLoop b (n + a) (2 ^ a * pow2n) (cIntervalLoop a n pow2n iv) := by
  induction a generalizing n pow2n iv with
  | zero => simp [cIntervalLoop]
  | succ a ih =>
      rw [show a + 1 + b = a + b + 1 by omega, cIntervalLoop, cIntervalLoop, ih]
      congr 1
      · omega
      · ring

private lemma tailB_96_step (k : ℕ) :
    ((96 + (k + 1) : ℕ) : ℝ) ^ 3 / 2 ^ (96 + (k + 1)) ≤
      (5 / 8 : ℝ) * (((96 + k : ℕ) : ℝ) ^ 3 / 2 ^ (96 + k)) := by
  set y : ℝ := (k : ℝ)
  have hy : 0 ≤ y := Nat.cast_nonneg k
  have hpoly : 0 ≤ 5 * (y + 96) ^ 3 - 4 * (y + 97) ^ 3 := by
    have hid :
        5 * (y + 96) ^ 3 - 4 * (y + 97) ^ 3 =
          y ^ 3 + 276 * y ^ 2 + 25332 * y + 772988 := by
      ring
    rw [hid]
    positivity
  have h1 : ((96 + (k + 1) : ℕ) : ℝ) = y + 97 := by
    push_cast
    ring
  have h2 : ((96 + k : ℕ) : ℝ) = y + 96 := by
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (96 + (k + 1)) = 2 * 2 ^ (96 + k) := by
    rw [show 96 + (k + 1) = (96 + k) + 1 by omega, pow_succ, mul_comm]
  rw [h1, h2, hpow]
  have hden : (0 : ℝ) < 2 ^ (96 + k) := by positivity
  calc
    (y + 97) ^ 3 / (2 * 2 ^ (96 + k))
      = (4 * (y + 97) ^ 3) / (8 * 2 ^ (96 + k)) := by ring
    _ ≤ (5 * (y + 96) ^ 3) / (8 * 2 ^ (96 + k)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (5 / 8 : ℝ) * ((y + 96) ^ 3 / 2 ^ (96 + k)) := by ring

private lemma firstOrderCoeff_95_sub_le (d : ℕ) :
    firstOrderCoeff 95 - firstOrderCoeff (95 + d) ≤ 1 / 2 ^ 71 := by
  have hsum :
      firstOrderCoeff 95 - firstOrderCoeff (95 + d) ≤
        2 * ∑ k ∈ Finset.range d, linearRecB (96 + k) := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have hrec := firstOrderCoeff_linear_rec (by omega : 7 ≤ 95 + (d + 1))
        rw [show 95 + (d + 1) - 1 = 95 + d by omega] at hrec
        have hle5 : firstOrderCoeff (95 + d) ≤ firstOrderCoeff 5 := by
          rcases eq_or_lt_of_le (by omega : 5 ≤ 95 + d) with heq | hlt
          · rw [← heq]
          · exact (firstOrderCoeff_strictAnti le_rfl hlt).le
        have hle2 : firstOrderCoeff (95 + d) ≤ 2 := by
          linarith [firstOrderCoeff_five]
        have hBpos : 0 < linearRecB (95 + (d + 1)) := linearRecB_pos _
        have hAnonneg : 0 ≤ linearRecA (95 + (d + 1)) := linearRecA_nonneg _
        have hstep :
            firstOrderCoeff (95 + d) - firstOrderCoeff (95 + (d + 1)) ≤
              2 * linearRecB (96 + d) := by
          rw [show 95 + (d + 1) = 96 + d by omega] at hrec hBpos hAnonneg ⊢
          have hmul : linearRecB (96 + d) * firstOrderCoeff (95 + d) ≤ linearRecB (96 + d) * 2 :=
            mul_le_mul_of_nonneg_left hle2 hBpos.le
          linarith
        linarith
  have hgeom :
      ∀ k : ℕ,
        ((96 + k : ℕ) : ℝ) ^ 3 / 2 ^ (96 + k) ≤
          (5 / 8 : ℝ) ^ k * ((96 : ℝ) ^ 3 / 2 ^ 96) :=
    fun k =>
      le_geom (u := fun j => ((96 + j : ℕ) : ℝ) ^ 3 / 2 ^ (96 + j)) (c := 5 / 8)
        (by norm_num) k fun j _ => tailB_96_step j
  have hB_sum :
      ∑ k ∈ Finset.range d, linearRecB (96 + k) ≤
        5 * ((96 : ℝ) ^ 3 / 2 ^ 96) * ∑ k ∈ Finset.range d, (5 / 8 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      linearRecB (96 + k)
        ≤ 5 * (((96 + k : ℕ) : ℝ) ^ 3 / 2 ^ (96 + k)) :=
            linearRecB_le_five_mul (by omega : 1 ≤ 96 + k)
      _ ≤ 5 * ((5 / 8 : ℝ) ^ k * ((96 : ℝ) ^ 3 / 2 ^ 96)) :=
          mul_le_mul_of_nonneg_left (hgeom k) (by norm_num)
      _ = 5 * ((96 : ℝ) ^ 3 / 2 ^ 96) * (5 / 8 : ℝ) ^ k := by ring
  have hgeom_sum : ∑ k ∈ Finset.range d, (5 / 8 : ℝ) ^ k ≤ 8 / 3 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 1)).sum_le_tsum
      (Finset.range d) (fun k _ => pow_nonneg (by norm_num) k)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    linarith
  have hnum : 2 * (5 * ((96 : ℝ) ^ 3 / 2 ^ 96) * (8 / 3 : ℝ)) ≤ 1 / 2 ^ 71 := by
    norm_num
  have hnonneg : 0 ≤ 5 * ((96 : ℝ) ^ 3 / 2 ^ 96) := by positivity
  calc
    firstOrderCoeff 95 - firstOrderCoeff (95 + d)
      ≤ 2 * ∑ k ∈ Finset.range d, linearRecB (96 + k) := hsum
    _ ≤ 2 * (5 * ((96 : ℝ) ^ 3 / 2 ^ 96) * ∑ k ∈ Finset.range d, (5 / 8 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hB_sum (by norm_num)
    _ ≤ 2 * (5 * ((96 : ℝ) ^ 3 / 2 ^ 96) * (8 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom_sum hnonneg) (by norm_num)
    _ ≤ 1 / 2 ^ 71 := hnum

private def iv28 : ℤ × ℤ :=
  (2159407559980193788136280027019, 2159407559980193788136280027055)

private def iv50 : ℤ × ℤ :=
  (2159407000141526217291596796247, 2159407000141526217291596796327)

private def iv72 : ℤ × ℤ :=
  (2159407000140895937856698628807, 2159407000140895937856698628931)

private def iv95 : ℤ × ℤ :=
  (2159407000140895937455715245006, 2159407000140895937455715245176)

private lemma iv28_eq :
    cIntervalLoop 22 7 128 (113337 * 2 ^ 84, 113337 * 2 ^ 84) = iv28 := by
  decide

private lemma iv50_eq :
    cIntervalLoop 22 29 (2 ^ 22 * 128) iv28 = iv50 := by
  decide

private lemma iv72_eq :
    cIntervalLoop 22 51 (2 ^ 22 * (2 ^ 22 * 128)) iv50 = iv72 := by
  decide

private lemma iv95_eq :
    cIntervalLoop 23 73 (2 ^ 22 * (2 ^ 22 * (2 ^ 22 * 128))) iv72 = iv95 := by
  decide

private lemma iv95_eq_loop :
    cIntervalLoop 89 7 128 (113337 * 2 ^ 84, 113337 * 2 ^ 84) = iv95 := by
  rw [show (89 : ℕ) = 22 + 67 by rfl, cIntervalLoop_add, iv28_eq]
  rw [show (67 : ℕ) = 22 + 45 by rfl, cIntervalLoop_add, show 7 + 22 = 29 by rfl, iv50_eq]
  rw [show (45 : ℕ) = 22 + 23 by rfl, cIntervalLoop_add, show 29 + 22 = 51 by rfl, iv72_eq]
  rw [show 51 + 22 = 73 by rfl, iv95_eq]

private lemma iv95_check :
    170347176087173673645 * (2 ^ 100 : ℤ) < (iv95.1 - 2 ^ 29) * (10 ^ 20 : ℤ) ∧
      iv95.2 * (10 ^ 20 : ℤ) < 170347176087173673646 * (2 ^ 100 : ℤ) := by
  decide

/-- 20-digit rational certification of `belowLimit`:
`1.70347176087173673645 < belowLimit < 1.70347176087173673646`. -/
theorem belowLimit_approx :
    (170347176087173673645 / 10 ^ 20 : ℝ) < belowLimit ∧
      belowLimit < (170347176087173673646 / 10 ^ 20 : ℝ) := by
  let iv0 : ℤ × ℤ := (113337 * 2 ^ 84, 113337 * 2 ^ 84)
  have hbase_lo : (iv0.1 : ℝ) / 2 ^ 100 ≤ firstOrderCoeff (7 - 1) := by
    rw [show (7 : ℕ) - 1 = 6 by rfl, firstOrderCoeff_six]
    dsimp only [iv0]
    push_cast
    norm_num
  have hbase_hi : firstOrderCoeff (7 - 1) ≤ (iv0.2 : ℝ) / 2 ^ 100 := by
    rw [show (7 : ℕ) - 1 = 6 by rfl, firstOrderCoeff_six]
    dsimp only [iv0]
    push_cast
    norm_num
  obtain ⟨hlo95, hhi95⟩ :=
    cIntervalLoop_sound 89 7 (by omega) 128 (by norm_num) iv0 hbase_lo hbase_hi
  rw [show 7 + 89 - 1 = 95 by rfl] at hlo95 hhi95
  change ((cIntervalLoop 89 7 128 (113337 * 2 ^ 84, 113337 * 2 ^ 84)).1 : ℝ) / 2 ^ 100 ≤
      firstOrderCoeff 95 at hlo95
  change firstOrderCoeff 95 ≤
      ((cIntervalLoop 89 7 128 (113337 * 2 ^ 84, 113337 * 2 ^ 84)).2 : ℝ) / 2 ^ 100 at hhi95
  rw [iv95_eq_loop] at hlo95 hhi95
  have hL_le : belowLimit ≤ firstOrderCoeff 95 := by
    rw [belowLimit_def]
    simpa only [show 90 + 5 = 95 by rfl] using ciInf_le bddBelow_firstOrderCoeff_tail 90
  have hL_ge : firstOrderCoeff 95 - 1 / 2 ^ 71 ≤ belowLimit := by
    have htend :
        Tendsto (fun d : ℕ => firstOrderCoeff (95 + d)) atTop (𝓝 belowLimit) := by
      refine ((tendsto_add_atTop_iff_nat 95).mpr tendsto_firstOrderCoeff).congr fun d => ?_
      rw [add_comm]
    refine ge_of_tendsto htend (Eventually.of_forall fun d => ?_)
    linarith [firstOrderCoeff_95_sub_le d]
  obtain ⟨hchk_lo, hchk_hi⟩ := iv95_check
  have hchk_lo_r :
      (170347176087173673645 : ℝ) * 2 ^ 100 < ((iv95.1 : ℝ) - 2 ^ 29) * 10 ^ 20 := by
    exact_mod_cast hchk_lo
  have hchk_hi_r :
      (iv95.2 : ℝ) * 10 ^ 20 < (170347176087173673646 : ℝ) * 2 ^ 100 := by
    exact_mod_cast hchk_hi
  refine ⟨?_, ?_⟩
  · have h1 :
        (170347176087173673645 / 10 ^ 20 : ℝ) < ((iv95.1 : ℝ) - 2 ^ 29) / 2 ^ 100 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact hchk_lo_r
    have h2 : ((iv95.1 : ℝ) - 2 ^ 29) / 2 ^ 100 = (iv95.1 : ℝ) / 2 ^ 100 - 1 / 2 ^ 71 := by
      ring
    linarith
  · have h1 : (iv95.2 : ℝ) / 2 ^ 100 < (170347176087173673646 / 10 ^ 20 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact hchk_hi_r
    linarith

/-! ### First-order shape of `n ↦ w_{n, p}` near `p = 1/2` -/

/-- First-order asymptotic expansion for consecutive differences: for every `n ≥ 2`,
`w_{n-1, 1/2 - δ} - w_{n, 1/2 - δ} = (c_n - c_{n-1}) δ + O(δ^2)` as `δ → 0⁺`. -/
theorem optWinProb_gap_first_order (n : ℕ) (hn : 2 ≤ n) :
    (fun δ : ℝ =>
      optWinProb (n - 1) (1 / 2 - δ) - optWinProb n (1 / 2 - δ) -
        (firstOrderCoeff n - firstOrderCoeff (n - 1)) * δ)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun δ : ℝ => δ ^ 2) := by
  have hsub := (deficit_first_order n (by omega)).sub (deficit_first_order (n - 1) (by omega))
  have heq :
      (fun δ : ℝ =>
        deficit n (1 / 2 - δ) - firstOrderCoeff n * δ -
          (deficit (n - 1) (1 / 2 - δ) - firstOrderCoeff (n - 1) * δ)) =
      (fun δ : ℝ =>
        optWinProb (n - 1) (1 / 2 - δ) - optWinProb n (1 / 2 - δ) -
          (firstOrderCoeff n - firstOrderCoeff (n - 1)) * δ) := by
    ext δ
    rw [deficit_def, deficit_def]
    ring
  rwa [heq] at hsub

private lemma optWinProb_lt_of_firstOrderCoeff_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcoeff : firstOrderCoeff n < firstOrderCoeff m) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → optWinProb m (1 / 2 - δ) < optWinProb n (1 / 2 - δ) := by
  obtain ⟨Cm, _, hCm⟩ := deficit_first_order_bound m hm
  obtain ⟨Cn, _, hCn⟩ := deficit_first_order_bound n hn
  set gap : ℝ := firstOrderCoeff m - firstOrderCoeff n
  have hgap : 0 < gap := sub_pos.mpr hcoeff
  set C : ℝ := Cm + Cn + 1
  have hC : 0 < C := by positivity
  refine ⟨min (1 / 2) (gap / (2 * C)), lt_min (by norm_num) (by positivity), fun δ hδ0 hδ => ?_⟩
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ_gap : δ < gap / (2 * C) := lt_of_lt_of_le hδ (min_le_right _ _)
  have h1 := (abs_sub_le_iff.mp (hCm δ hδ0 hδ_half)).2
  have h2 := (abs_sub_le_iff.mp (hCn δ hδ0 hδ_half)).1
  rw [deficit_def] at h1 h2
  have hCδ : (Cm + Cn) * δ < C * δ := by
    have hlt : Cm + Cn < C := by linarith
    exact mul_lt_mul_of_pos_right hlt hδ0
  have hCδ_half : C * δ < gap / 2 := by
    rw [← div_div] at hδ_gap
    exact (lt_div_iff₀' hC).mp hδ_gap
  have hquad : (Cm + Cn) * δ ^ 2 < (1 / 2 : ℝ) * (gap * δ) := by
    calc
      (Cm + Cn) * δ ^ 2 = ((Cm + Cn) * δ) * δ := by ring
      _ < (gap / 2) * δ := mul_lt_mul_of_pos_right (by linarith) hδ0
      _ = (1 / 2 : ℝ) * (gap * δ) := by ring
  have hdiff :
      optWinProb m (1 / 2 - δ) - optWinProb n (1 / 2 - δ) ≤ (Cm + Cn) * δ ^ 2 - gap * δ := by
    dsimp only [gap]
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * (gap * δ) := by positivity
  linarith

/-- To first order in `δ > 0`, `n ↦ optWinProb n (1 / 2 - δ)` has a strict local minimum at
`n = 5`. -/
theorem optWinProb_local_min_at_five :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      optWinProb 5 (1 / 2 - δ) < optWinProb 4 (1 / 2 - δ) ∧
        optWinProb 5 (1 / 2 - δ) < optWinProb 6 (1 / 2 - δ) := by
  have hc45 : firstOrderCoeff 4 < firstOrderCoeff 5 := firstOrderCoeff_small_chain.2.2.2.1
  have hc65 : firstOrderCoeff 6 < firstOrderCoeff 5 := by
    rw [firstOrderCoeff_six, firstOrderCoeff_five]
    norm_num
  obtain ⟨δ₁, hδ₁, h4⟩ := optWinProb_lt_of_firstOrderCoeff_lt (by omega) (by omega) hc45
  obtain ⟨δ₂, hδ₂, h6⟩ := optWinProb_lt_of_firstOrderCoeff_lt (by omega) (by omega) hc65
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ h0 hlt => ?_⟩
  exact ⟨h4 δ h0 (lt_of_lt_of_le hlt (min_le_left _ _)),
    h6 δ h0 (lt_of_lt_of_le hlt (min_le_right _ _))⟩

/-- For every finite horizon `N`, `n = 5` is the unique global minimum of
`n ↦ optWinProb n (1 / 2 - δ)` on `{1, ..., N}` for sufficiently small `δ > 0`. -/
theorem optWinProb_unique_min_on_Icc (N : ℕ) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ n : ℕ, 1 ≤ n → n ≤ N → n ≠ 5 →
      optWinProb 5 (1 / 2 - δ) < optWinProb n (1 / 2 - δ) := by
  induction N with
  | zero =>
      exact ⟨1, one_pos, fun δ _ _ n hn1 hn0 _ => by omega⟩
  | succ N ih =>
      obtain ⟨δ₁, hδ₁, hIH⟩ := ih
      by_cases h5 : N + 1 = 5
      · refine ⟨δ₁, hδ₁, fun δ h0 hlt n hn1 hnle hne => ?_⟩
        rw [h5] at hnle
        exact hIH δ h0 hlt n hn1 (by omega) hne
      · have hcoeff : firstOrderCoeff (N + 1) < firstOrderCoeff 5 := by
          obtain ⟨h12, h23, h34, h45, _⟩ := firstOrderCoeff_small_chain
          rcases lt_trichotomy (N + 1) 5 with hlt | heq | hgt
          · rcases (by omega : N + 1 = 1 ∨ N + 1 = 2 ∨ N + 1 = 3 ∨ N + 1 = 4) with
              h | h | h | h <;> rw [h]
            · exact h12.trans (h23.trans (h34.trans h45))
            · exact h23.trans (h34.trans h45)
            · exact h34.trans h45
            · exact h45
          · exact absurd heq h5
          · exact firstOrderCoeff_strictAnti le_rfl hgt
        obtain ⟨δ₂, hδ₂, hN1⟩ :=
          optWinProb_lt_of_firstOrderCoeff_lt (by omega) (by omega) hcoeff
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ h0 hlt n hn1 hnle hne => ?_⟩
        rcases eq_or_lt_of_le hnle with rfl | hltN
        · exact hN1 δ h0 (lt_of_lt_of_le hlt (min_le_right _ _))
        · exact hIH δ h0 (lt_of_lt_of_le hlt (min_le_left _ _)) n hn1 (by omega) hne

/-- For every `n ≥ 5`, `optWinProb n (1 / 2 - δ) < optWinProb (n + 1) (1 / 2 - δ)` for
sufficiently small `δ > 0`. -/
theorem optWinProb_eventually_increasing_first_order (n : ℕ) (hn : 5 ≤ n) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      optWinProb n (1 / 2 - δ) < optWinProb (n + 1) (1 / 2 - δ) :=
  optWinProb_lt_of_firstOrderCoeff_lt (by omega) (by omega)
    (firstOrderCoeff_strictAnti hn (by omega))

/-- For every `n ≥ 6`, `optWinProb` has no first-order local maximum at `n`: for sufficiently
small `δ > 0`, `optWinProb n (1 / 2 - δ) < optWinProb (n + 1) (1 / 2 - δ)`. -/
theorem optWinProb_no_first_order_local_max (n : ℕ) (hn : 6 ≤ n) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ¬ (optWinProb (n - 1) (1 / 2 - δ) < optWinProb n (1 / 2 - δ) ∧
         optWinProb (n + 1) (1 / 2 - δ) < optWinProb n (1 / 2 - δ)) := by
  obtain ⟨δ₀, hδ₀, hinc⟩ := optWinProb_eventually_increasing_first_order n (by omega)
  refine ⟨δ₀, hδ₀, fun δ h0 hlt ⟨_, hgt⟩ => ?_⟩
  have hlt' := hinc δ h0 hlt
  linarith

/-! ### Exact rational verification of non-perturbative local extrema -/

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  rw [tri, tri, show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))

private def bellmanIntSum (m : ℕ) (numP qP denP : ℤ) :
    ℕ → ℤ → ℤ → List ℤ → ℤ → ℤ
  | 0, _, _, _, acc => acc
  | _ + 1, _, _, [], acc => acc
  | j + 1, curMax, scale, u :: us, acc =>
      let m' := max curMax (u * scale)
      let wt := ((Nat.choose m (j + 1) : ℕ) : ℤ) * numP ^ (m - (j + 1)) * qP ^ (j + 1)
      bellmanIntSum m numP qP denP j m' (scale * denP ^ (j + 1)) us (acc + wt * m')

private def optWinProbIntStep (numP denP : ℤ) (prev : List ℤ) (denPow : ℤ) : List ℤ × ℤ :=
  let n := prev.length - 1
  let qP := denP - numP
  let init := numP ^ (n + 1) * denPow
  let uNext := bellmanIntSum (n + 1) numP qP denP n (prev.headD 1) 1 prev init
  (uNext :: prev, denPow * denP ^ (n + 1))

private def optWinProbIntExtend : ℕ → ℤ → ℤ → List ℤ × ℤ → List ℤ × ℤ
  | 0, _, _, res => res
  | k + 1, numP, denP, res =>
      optWinProbIntExtend k numP denP (optWinProbIntStep numP denP res.1 res.2)

private def optWinProbList (N : ℕ) (p : ℚ) : List ℚ :=
  let res := optWinProbIntExtend N p.num p.den ([1], 1)
  (List.range (N + 1)).map fun n =>
    Rat.divInt (res.1.getD (N - n) 0) (p.den ^ tri n)

private lemma sup'_Icc_insert_succ (j k : ℕ) (hjk : j ≤ k) (f : ℕ → ℝ) :
    max (f (k + 1)) ((insert j (Finset.Icc j k)).sup' (Finset.insert_nonempty _ _) f) =
      (insert j (Finset.Icc j (k + 1))).sup' (Finset.insert_nonempty _ _) f := by
  have hset :
      insert j (Finset.Icc j (k + 1)) = insert (k + 1) (insert j (Finset.Icc j k)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := Finset.sup'_insert (b := k + 1) (Finset.insert_nonempty j (Finset.Icc j k)) f
  rw [← h]
  congr 1
  exact hset.symm

private lemma bellmanIntSum_real (n k : ℕ) (hkn : k ≤ n) (numP denP : ℤ) (hden : (0 : ℝ) < denP)
    (curMax scale acc : ℤ) (us : List ℤ)
    (hscale : (scale : ℝ) = (denP : ℝ) ^ (tri n - tri k))
    (hus : k ≤ us.length ∧
      ∀ i < k, ((us.getD i 0 : ℤ) : ℝ) =
        optWinProb (k - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (k - i)) :
    ((bellmanIntSum (n + 1) numP (denP - numP) denP k curMax scale us acc : ℤ) : ℝ) =
      (acc : ℝ) + (denP : ℝ) ^ tri (n + 1) *
        ∑ j ∈ Finset.Icc 1 k,
          (Nat.choose (n + 1) j : ℝ) * ((numP : ℝ) / denP) ^ (n + 1 - j) *
            (1 - (numP : ℝ) / denP) ^ j *
            max ((curMax : ℝ) / (denP : ℝ) ^ tri n)
              ((insert j (Finset.Icc j k)).sup' (Finset.insert_nonempty _ _)
                (fun r => optWinProb r ((numP : ℝ) / denP))) := by
  set p : ℝ := (numP : ℝ) / denP
  set f : ℕ → ℝ := fun r => optWinProb r p
  induction k generalizing curMax scale us acc with
  | zero =>
      simp [bellmanIntSum]
  | succ k ih =>
      rcases us with _ | ⟨u, us'⟩
      · simp at hus
      · have hlen' : k ≤ us'.length := by
          have := hus.1
          simp only [List.length_cons] at this
          omega
        have hu_eq : (u : ℝ) = f (k + 1) * (denP : ℝ) ^ tri (k + 1) := by
          have := hus.2 0 (by omega)
          simpa only [List.getD_cons_zero, Nat.sub_zero] using this
        have hus' : ∀ i < k, ((us'.getD i 0 : ℤ) : ℝ) = f (k - i) * (denP : ℝ) ^ tri (k - i) := by
          intro i hik
          have := hus.2 (i + 1) (by omega)
          simpa only [List.getD_cons_succ, show k + 1 - (i + 1) = k - i by omega] using this
        have htri_le : tri (k + 1) ≤ tri n := tri_mono hkn
        have huscale : ((u * scale : ℤ) : ℝ) = f (k + 1) * (denP : ℝ) ^ tri n := by
          push_cast
          rw [hu_eq, hscale, mul_assoc, ← pow_add, Nat.add_sub_cancel' htri_le]
        have hscale' : ((scale * denP ^ (k + 1) : ℤ) : ℝ) = (denP : ℝ) ^ (tri n - tri k) := by
          push_cast
          rw [hscale, ← pow_add]
          congr 1
          have hts := tri_succ k
          omega
        have hD_pos : (0 : ℝ) < (denP : ℝ) ^ tri n := pow_pos hden _
        have hD_ne : (denP : ℝ) ^ tri n ≠ 0 := hD_pos.ne'
        have hmax_eq :
            ((max curMax (u * scale) : ℤ) : ℝ) =
              (denP : ℝ) ^ tri n * max ((curMax : ℝ) / (denP : ℝ) ^ tri n) (f (k + 1)) := by
          rw [Int.cast_max, huscale, mul_max_of_nonneg _ _ hD_pos.le]
          congr 1
          · field_simp
          · ring
        have hwt_eq :
            ((((Nat.choose (n + 1) (k + 1) : ℕ) : ℤ) * numP ^ (n + 1 - (k + 1)) *
                (denP - numP) ^ (k + 1) : ℤ) : ℝ) * (denP : ℝ) ^ tri n =
              (denP : ℝ) ^ tri (n + 1) *
                ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (n + 1 - (k + 1)) * (1 - p) ^ (k + 1)) := by
          have hnumP : (numP : ℝ) = p * (denP : ℝ) := by
            dsimp only [p]
            field_simp
          have hqP : (denP : ℝ) - (numP : ℝ) = (1 - p) * (denP : ℝ) := by
            dsimp only [p]
            field_simp
          have hpow_den :
              (denP : ℝ) ^ (n - k) * (denP : ℝ) ^ (k + 1) * (denP : ℝ) ^ tri n =
                (denP : ℝ) ^ tri (n + 1) := by
            rw [← pow_add, show n - k + (k + 1) = n + 1 by omega, ← pow_add,
              add_comm (n + 1) (tri n), tri_succ n]
          push_cast
          rw [hqP, hnumP, mul_pow, mul_pow]
          calc
            (Nat.choose (n + 1) (k + 1) : ℝ) * (p ^ (n - k) * (denP : ℝ) ^ (n - k)) *
                ((1 - p) ^ (k + 1) * (denP : ℝ) ^ (k + 1)) * (denP : ℝ) ^ tri n
              = ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (n - k) * (1 - p) ^ (k + 1)) *
                  ((denP : ℝ) ^ (n - k) * (denP : ℝ) ^ (k + 1) * (denP : ℝ) ^ tri n) := by
                  ring
            _ = (denP : ℝ) ^ tri (n + 1) *
                  ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (n - k) * (1 - p) ^ (k + 1)) := by
                  rw [hpow_den]
                  ring
        have hsup_self :
            (insert (k + 1) (Finset.Icc (k + 1) (k + 1))).sup'
              (Finset.insert_nonempty _ _) f = f (k + 1) := by
          refine le_antisymm ?_
            (Finset.le_sup' f (Finset.mem_insert_self (k + 1) (Finset.Icc (k + 1) (k + 1))))
          refine Finset.sup'_le _ _ fun r hr => ?_
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact le_rfl
          · have hrm := Finset.mem_Icc.mp hr'
            have hrk : r = k + 1 := by omega
            subst hrk
            exact le_rfl
        have hterm_top :
            (((((Nat.choose (n + 1) (k + 1) : ℕ) : ℤ) * numP ^ (n + 1 - (k + 1)) *
                (denP - numP) ^ (k + 1) * max curMax (u * scale) : ℤ)) : ℝ) =
              (denP : ℝ) ^ tri (n + 1) *
                ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (n + 1 - (k + 1)) * (1 - p) ^ (k + 1) *
                  max ((curMax : ℝ) / (denP : ℝ) ^ tri n)
                    ((insert (k + 1) (Finset.Icc (k + 1) (k + 1))).sup'
                      (Finset.insert_nonempty _ _) f)) := by
          rw [Int.cast_mul, hmax_eq, ← mul_assoc, hwt_eq, hsup_self]
          ring
        have ih' := ih (by omega) (max curMax (u * scale)) (scale * denP ^ (k + 1))
          (acc + ((Nat.choose (n + 1) (k + 1) : ℕ) : ℤ) * numP ^ (n + 1 - (k + 1)) *
            (denP - numP) ^ (k + 1) * max curMax (u * scale))
          us' hscale' ⟨hlen', hus'⟩
        rw [bellmanIntSum, ih', Int.cast_add, hterm_top,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, add_assoc]
        congr 1
        rw [add_comm]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm := Finset.mem_Icc.mp hj
        congr 1
        have hcur_div :
            ((max curMax (u * scale) : ℤ) : ℝ) / (denP : ℝ) ^ tri n =
              max ((curMax : ℝ) / (denP : ℝ) ^ tri n) (f (k + 1)) := by
          rw [hmax_eq, mul_div_cancel_left₀ _ hD_ne]
        rw [hcur_div, max_assoc, sup'_Icc_insert_succ j k hjm.2 f]

private lemma optWinProbIntExtend_spec (k n : ℕ) (numP denP : ℤ) (hden : (0 : ℝ) < denP)
    (prev : List ℤ)
    (hlen : prev.length = n + 1)
    (hget : ∀ i ≤ n, ((prev.getD i 0 : ℤ) : ℝ) =
      optWinProb (n - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (n - i)) :
    (optWinProbIntExtend k numP denP (prev, denP ^ tri n)).1.length = n + k + 1 ∧
      (optWinProbIntExtend k numP denP (prev, denP ^ tri n)).2 = denP ^ tri (n + k) ∧
      ∀ i ≤ n + k,
        (((optWinProbIntExtend k numP denP (prev, denP ^ tri n)).1.getD i 0 : ℤ) : ℝ) =
          optWinProb (n + k - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (n + k - i) := by
  induction k generalizing n prev with
  | zero =>
      exact ⟨hlen, rfl, hget⟩
  | succ k ih =>
      rw [optWinProbIntExtend, optWinProbIntStep]
      have hlen_sub : prev.length - 1 = n := by omega
      rw [hlen_sub]
      have hhead :
          ((prev.headD 1 : ℤ) : ℝ) =
            optWinProb n ((numP : ℝ) / denP) * (denP : ℝ) ^ tri n := by
        cases hprev : prev with
        | nil =>
            rw [hprev] at hlen
            simp at hlen
        | cons x xs =>
            have h0 := hget 0 (Nat.zero_le n)
            simp only [hprev, List.getD_cons_zero, Nat.sub_zero] at h0
            simp [h0]
      have hbell := bellmanIntSum_real n n le_rfl numP denP hden (prev.headD 1) 1
        (numP ^ (n + 1) * denP ^ tri n) prev (by simp) ⟨by omega, fun i hi => hget i (by omega)⟩
      have hD_ne : ((denP : ℝ) ^ tri n) ≠ 0 := (pow_pos hden _).ne'
      have hcur_div :
          ((prev.headD 1 : ℤ) : ℝ) / (denP : ℝ) ^ tri n = optWinProb n ((numP : ℝ) / denP) := by
        rw [hhead, mul_div_cancel_right₀ _ hD_ne]
      have hinit_eq :
          ((numP ^ (n + 1) * denP ^ tri n : ℤ) : ℝ) =
            (denP : ℝ) ^ tri (n + 1) * ((numP : ℝ) / denP) ^ (n + 1) := by
        push_cast
        rw [div_pow, tri_succ n, pow_add]
        have hden_ne : (denP : ℝ) ^ (n + 1) ≠ 0 := (pow_pos hden _).ne'
        field_simp
        ring
      have huNext :
          ((bellmanIntSum (n + 1) numP (denP - numP) denP n (prev.headD 1) 1 prev
              (numP ^ (n + 1) * denP ^ tri n) : ℤ) : ℝ) =
            optWinProb (n + 1) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (n + 1) := by
        rw [hbell, hinit_eq, ← mul_add, optWinProb_succ, mul_comm ((denP : ℝ) ^ tri (n + 1))]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm := Finset.mem_Icc.mp hj
        congr 1
        rw [hcur_div]
        exact max_eq_right (Finset.le_sup' (fun r => optWinProb r ((numP : ℝ) / denP))
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hjm.2, le_rfl⟩) :
            n ∈ insert j (Finset.Icc j n)))
      have hden_next : denP ^ tri n * denP ^ (n + 1) = denP ^ tri (n + 1) := by
        rw [← pow_add, tri_succ n]
      rw [hden_next]
      set uNext := bellmanIntSum (n + 1) numP (denP - numP) denP n (prev.headD 1) 1 prev
        (numP ^ (n + 1) * denP ^ tri n)
      have hlen_next : (uNext :: prev).length = (n + 1) + 1 := by
        simp [hlen]
      have hget_next :
          ∀ i ≤ n + 1,
            (((uNext :: prev).getD i 0 : ℤ) : ℝ) =
              optWinProb (n + 1 - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (n + 1 - i) := by
        intro i hi
        cases i with
        | zero =>
            simp only [List.getD_cons_zero, Nat.sub_zero]
            exact huNext
        | succ i =>
            simp only [List.getD_cons_succ, show n + 1 - (i + 1) = n - i by omega]
            exact hget i (by omega)
      have ih' := ih (n + 1) (uNext :: prev) hlen_next hget_next
      simpa only [show n + 1 + k = n + (k + 1) by omega] using ih'

private lemma optWinProbIntExtend_from_zero (N : ℕ) (numP denP : ℤ) (hden : (0 : ℝ) < denP) :
    ∀ i ≤ N,
      (((optWinProbIntExtend N numP denP ([1], 1)).1.getD i 0 : ℤ) : ℝ) =
        optWinProb (N - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (N - i) := by
  have hbase : ∀ i ≤ 0, ((([1] : List ℤ).getD i 0 : ℤ) : ℝ) =
      optWinProb (0 - i) ((numP : ℝ) / denP) * (denP : ℝ) ^ tri (0 - i) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [tri]
  have hspec := optWinProbIntExtend_spec N 0 numP denP hden [1] rfl hbase
  simp only [zero_add, tri_zero, pow_zero] at hspec
  exact hspec.2.2

private lemma optWinProbList_getElem (N : ℕ) (p : ℚ) (n : ℕ) (hn : n ≤ N) :
    ((optWinProbList N p)[n]! : ℝ) = optWinProb n (p : ℝ) := by
  have hden_pos : (0 : ℝ) < (p.den : ℤ) := by
    exact_mod_cast p.pos
  have hget := optWinProbIntExtend_from_zero N p.num p.den hden_pos (N - n) (by omega)
  have hp_eq : ((p.num : ℝ) / ((p.den : ℤ) : ℝ)) = (p : ℝ) := by
    rw [Int.cast_natCast, Rat.cast_def]
  rw [show N - (N - n) = n by omega, hp_eq] at hget
  have hlen_list : (optWinProbList N p).length = N + 1 := by
    simp [optWinProbList]
  have hn_lt : n < (optWinProbList N p).length := by omega
  rw [getElem!_pos (optWinProbList N p) n hn_lt]
  simp only [optWinProbList, List.getElem_map, List.getElem_range]
  rw [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hden_ne : (((p.den : ℤ) ^ tri n : ℤ) : ℝ) ≠ 0 := by
    push_cast
    exact (pow_pos hden_pos _).ne'
  push_cast at hget hden_ne ⊢
  rw [hget, mul_div_cancel_right₀ _ hden_ne]

private def p45_res8 : List ℤ × ℤ :=
  ([28256042605966139381041424453208369656945624640,
    1103580261563899394820065593074222960,
    862015084031471455592712720,
    13470217086902980680,
    4217243520744,
    26569134,
    3402,
    9,
    1],
   68719476736000000000000000000000000000000000000)

private def p45_res11 : List ℤ × ℤ :=
  ([30346869640508420503453881291294426117223276423331979766543875000987603190427411411520,
    148171538348073435315418340191742042067954996232742540031491652639410880,
    14468785636173960607382958118792866928777235272595944378560,
    28256042605966139381041424453208369656945624640,
    1103580261563899394820065593074222960,
    862015084031471455592712720,
    13470217086902980680,
    4217243520744,
    26569134,
    3402,
    9,
    1],
   73786976294838206464000000000000000000000000000000000000000000000000000000000000000000)

private lemma optWinProbIntExtend_add (a b : ℕ) (numP denP : ℤ) (res : List ℤ × ℤ) :
    optWinProbIntExtend (a + b) numP denP res =
      optWinProbIntExtend b numP denP (optWinProbIntExtend a numP denP res) := by
  induction a generalizing res with
  | zero => simp [optWinProbIntExtend]
  | succ a ih =>
      rw [show a + 1 + b = a + b + 1 by omega, optWinProbIntExtend, optWinProbIntExtend, ih]

private lemma p45_res8_eq : optWinProbIntExtend 8 9 20 ([1], 1) = p45_res8 := by
  decide

private lemma p45_res11_eq : optWinProbIntExtend 3 9 20 p45_res8 = p45_res11 := by
  decide

private lemma p45_extrema_int :
    let res := optWinProbIntExtend 5 9 20 p45_res11
    let u16 := res.1.getD 0 0
    let u15 := res.1.getD 1 0
    let u14 := res.1.getD 2 0
    u14 * (20 : ℤ) ^ 31 < u15 * (20 : ℤ) ^ 16 ∧ u16 < u15 * (20 : ℤ) ^ 16 := by
  decide

private lemma p42_extrema_int :
    let res := optWinProbIntExtend 10 21 50 ([1], 1)
    let u10 := res.1.getD 0 0
    let u9 := res.1.getD 1 0
    let u8 := res.1.getD 2 0
    u8 * (50 : ℤ) ^ 19 < u9 * (50 : ℤ) ^ 10 ∧ u10 < u9 * (50 : ℤ) ^ 10 := by
  decide

private lemma p49_extrema_int :
    let res := optWinProbIntExtend 6 49 100 ([1], 1)
    let u6 := res.1.getD 0 0
    let u5 := res.1.getD 1 0
    let u4 := res.1.getD 2 0
    u5 * (100 : ℤ) ^ 6 < u4 * (100 : ℤ) ^ 11 ∧ u5 * (100 : ℤ) ^ 6 < u6 := by
  decide

/-- At `p = 0.42`, `n ↦ optWinProb n p` has a strict local maximum at `n = 9`. -/
theorem optWinProb_local_max_at_nine_p42 :
    optWinProb 8 (42 / 100) < optWinProb 9 (42 / 100) ∧
      optWinProb 10 (42 / 100) < optWinProb 9 (42 / 100) := by
  have hget := optWinProbIntExtend_from_zero 10 21 50 (by norm_num)
  have h8 := hget 2 (by omega)
  have h9 := hget 1 (by omega)
  have h10 := hget 0 (by omega)
  rw [show 10 - 2 = 8 by rfl, show tri 8 = 36 by decide] at h8
  rw [show 10 - 1 = 9 by rfl, show tri 9 = 45 by decide] at h9
  rw [show 10 - 0 = 10 by rfl, show tri 10 = 55 by decide] at h10
  have hp : ((21 : ℝ) / (50 : ℝ)) = 42 / 100 := by norm_num
  push_cast at h8 h9 h10
  rw [hp] at h8 h9 h10
  obtain ⟨h1, h2⟩ := p42_extrema_int
  have h1r :
      ((optWinProbIntExtend 10 21 50 ([1], 1)).1.getD 2 0 : ℝ) * 50 ^ 19 <
        ((optWinProbIntExtend 10 21 50 ([1], 1)).1.getD 1 0 : ℝ) * 50 ^ 10 := by
    exact_mod_cast h1
  have h2r :
      ((optWinProbIntExtend 10 21 50 ([1], 1)).1.getD 0 0 : ℝ) <
        ((optWinProbIntExtend 10 21 50 ([1], 1)).1.getD 1 0 : ℝ) * 50 ^ 10 := by
    exact_mod_cast h2
  rw [h8, h9] at h1r
  rw [h10, h9] at h2r
  have hpos : (0 : ℝ) < 50 ^ 55 := by positivity
  refine ⟨lt_of_mul_lt_mul_right (by linarith) hpos.le,
    lt_of_mul_lt_mul_right (by linarith) hpos.le⟩

/-- At `p = 0.45`, `n ↦ optWinProb n p` has a strict local maximum at `n = 15`. -/
theorem optWinProb_local_max_at_fifteen_p45 :
    optWinProb 14 (45 / 100) < optWinProb 15 (45 / 100) ∧
      optWinProb 16 (45 / 100) < optWinProb 15 (45 / 100) := by
  have hget := optWinProbIntExtend_from_zero 16 9 20 (by norm_num)
  have hsplit :
      optWinProbIntExtend 16 9 20 ([1], 1) = optWinProbIntExtend 5 9 20 p45_res11 := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, optWinProbIntExtend_add, p45_res8_eq,
      show (8 : ℕ) = 3 + 5 by rfl, optWinProbIntExtend_add, p45_res11_eq]
  rw [hsplit] at hget
  have h14 := hget 2 (by omega)
  have h15 := hget 1 (by omega)
  have h16 := hget 0 (by omega)
  rw [show 16 - 2 = 14 by rfl, show tri 14 = 105 by decide] at h14
  rw [show 16 - 1 = 15 by rfl, show tri 15 = 120 by decide] at h15
  rw [show 16 - 0 = 16 by rfl, show tri 16 = 136 by decide] at h16
  have hp : ((9 : ℝ) / (20 : ℝ)) = 45 / 100 := by norm_num
  push_cast at h14 h15 h16
  rw [hp] at h14 h15 h16
  obtain ⟨h1, h2⟩ := p45_extrema_int
  have h1r :
      ((optWinProbIntExtend 5 9 20 p45_res11).1.getD 2 0 : ℝ) * 20 ^ 31 <
        ((optWinProbIntExtend 5 9 20 p45_res11).1.getD 1 0 : ℝ) * 20 ^ 16 := by
    exact_mod_cast h1
  have h2r :
      ((optWinProbIntExtend 5 9 20 p45_res11).1.getD 0 0 : ℝ) <
        ((optWinProbIntExtend 5 9 20 p45_res11).1.getD 1 0 : ℝ) * 20 ^ 16 := by
    exact_mod_cast h2
  rw [h14, h15] at h1r
  rw [h16, h15] at h2r
  have hpos : (0 : ℝ) < 20 ^ 136 := by positivity
  refine ⟨lt_of_mul_lt_mul_right (by linarith) hpos.le,
    lt_of_mul_lt_mul_right (by linarith) hpos.le⟩

/-- At `p = 0.49`, `n ↦ optWinProb n p` has a strict local minimum at `n = 5`. -/
theorem optWinProb_local_min_at_five_p49 :
    optWinProb 5 (49 / 100) < optWinProb 4 (49 / 100) ∧
      optWinProb 5 (49 / 100) < optWinProb 6 (49 / 100) := by
  have hget := optWinProbIntExtend_from_zero 6 49 100 (by norm_num)
  have h4 := hget 2 (by omega)
  have h5 := hget 1 (by omega)
  have h6 := hget 0 (by omega)
  rw [show 6 - 2 = 4 by rfl, show tri 4 = 10 by decide] at h4
  rw [show 6 - 1 = 5 by rfl, show tri 5 = 15 by decide] at h5
  rw [show 6 - 0 = 6 by rfl, show tri 6 = 21 by decide] at h6
  have hp : ((49 : ℝ) / (100 : ℝ)) = 49 / 100 := by norm_num
  push_cast at h4 h5 h6
  rw [hp] at h4 h5 h6
  obtain ⟨h1, h2⟩ := p49_extrema_int
  have h1r :
      ((optWinProbIntExtend 6 49 100 ([1], 1)).1.getD 1 0 : ℝ) * 100 ^ 6 <
        ((optWinProbIntExtend 6 49 100 ([1], 1)).1.getD 2 0 : ℝ) * 100 ^ 11 := by
    exact_mod_cast h1
  have h2r :
      ((optWinProbIntExtend 6 49 100 ([1], 1)).1.getD 1 0 : ℝ) * 100 ^ 6 <
        ((optWinProbIntExtend 6 49 100 ([1], 1)).1.getD 0 0 : ℝ) := by
    exact_mod_cast h2
  rw [h5, h4] at h1r
  rw [h5, h6] at h2r
  have hpos : (0 : ℝ) < 100 ^ 21 := by positivity
  refine ⟨lt_of_mul_lt_mul_right (by linarith) hpos.le,
    lt_of_mul_lt_mul_right (by linarith) hpos.le⟩

end

end Papers.arxiv_2604_22991
