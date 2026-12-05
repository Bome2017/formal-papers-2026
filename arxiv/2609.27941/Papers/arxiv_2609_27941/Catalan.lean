module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Costa and Stefano Della Fiore, "A bandwidth refinement of the Erdős distinct subset
sums bound", arXiv:2609.27941, https://arxiv.org/abs/2609.27941. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27941.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Exact Catalan Decomposition and Asymptotic Estimate for `H_n`

This module formalizes Section 3 of *"A bandwidth refinement of the Erdős distinct subset sums
bound"* by Simone Costa and Stefano Della Fiore (`arXiv:2609.27941`):

* `DistinctSubsetSums.harperSum_two_mul`, `DistinctSubsetSums.harperSum_two_mul_add_one`
  (Lemma `lem:Catalan-decomposition`): exact identities
  $H_{2r} = \binom{2r}{r} + \Gamma_r$ and $H_{2r+1} = 2\binom{2r}{r} + \Gamma_r$ for $r \ge 1$.
* `DistinctSubsetSums.catalanTailSum_div_catalan_sub_abs_le`,
  `DistinctSubsetSums.catalanTailSum_div_catalan_sub_isBigO`,
  `DistinctSubsetSums.catalanTailSum_sub_four_thirds_mul_catalan_isBigO`
  (Lemma `lem:Catalan-tail`): the quantitative bound $|q_r - 4/3| \le 4/r$ ($r \ge 2$) and the
  asymptotic expansion $\Gamma_r = (4/3 + O(r^{-1})) C_{r-1}$.

## Source correspondence (`arXiv:2609.27941`)

* `\label{lem:Catalan-decomposition}`: `DistinctSubsetSums.harperSum_two_mul`,
  `DistinctSubsetSums.harperSum_two_mul_add_one`.
* `\label{lem:Catalan-tail}`: `DistinctSubsetSums.catalanTailSum_div_catalan_sub_abs_le`,
  `DistinctSubsetSums.catalanTailSum_div_catalan_sub_isBigO`,
  `DistinctSubsetSums.catalanTailSum_sub_four_thirds_mul_catalan_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DistinctSubsetSums

open Asymptotics Filter Finset

section CatalanIdentities

private theorem harperSum_two_mul_eq_pair_sum (r : ℕ) :
    harperSum (2 * r) =
      ∑ j ∈ Finset.range r, ((2 * j).choose j + (2 * j + 1).choose j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, harperSum_succ, harperSum_succ, ih, Finset.sum_range_succ]
    have h1 : (2 * r) / 2 = r := by omega
    have h2 : (2 * r + 1) / 2 = r := by omega
    rw [h1, h2]
    ring

private theorem centralBinom_succ_eq_two_mul (j : ℕ) :
    (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = j + (j + 1))]
  ring

private theorem succ_mul_choose_odd (j : ℕ) :
    (j + 1) * (2 * j + 1).choose j = (2 * j + 1) * (2 * j).choose j := by
  have h1 := Nat.add_one_mul_choose_eq (2 * j) j
  rw [← Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = j + (j + 1))] at h1
  linarith

private theorem pair_telescope_nat (j : ℕ) :
    2 * (2 * j).choose j + (2 * j + 1).choose j = (2 * (j + 1)).choose (j + 1) + catalan j := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) ?_
  have hcat : (j + 1) * catalan j = (2 * j).choose j := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hodd := succ_mul_choose_odd j
  have hnext := centralBinom_succ_eq_two_mul j
  calc
    (j + 1) * (2 * (2 * j).choose j + (2 * j + 1).choose j)
        = 2 * ((j + 1) * (2 * j).choose j) + (j + 1) * (2 * j + 1).choose j := by ring
    _ = 2 * ((j + 1) * (2 * j).choose j) + (2 * j + 1) * (2 * j).choose j := by rw [hodd]
    _ = 2 * ((2 * j + 1) * (2 * j).choose j) + (2 * j).choose j := by ring
    _ = 2 * ((j + 1) * (2 * j + 1).choose j) + (j + 1) * catalan j := by rw [hodd, hcat]
    _ = (j + 1) * (2 * (2 * j + 1).choose j + catalan j) := by ring
    _ = (j + 1) * ((2 * (j + 1)).choose (j + 1) + catalan j) := by rw [← hnext]

/-- Exact Catalan decomposition in even dimensions:
$H_{2r} = \binom{2r}{r} + \Gamma_r$ for every $r \ge 1$. -/
theorem harperSum_two_mul {r : ℕ} (hr : 1 ≤ r) :
    harperSum (2 * r) = (2 * r).choose r + catalanTailSum r := by
  let B : ℕ → ℕ := fun j ↦ (2 * j).choose j
  have hsum_pair :
      harperSum (2 * r) + ∑ j ∈ Finset.range r, B j =
        (∑ j ∈ Finset.range r, B (j + 1)) + ∑ j ∈ Finset.range r, catalan j := by
    rw [harperSum_two_mul_eq_pair_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt := pair_telescope_nat j
    dsimp only [B]
    omega
  have htele_all : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, B (j + 1)) + B 0 = (∑ j ∈ Finset.range m, B j) + B m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ (fun j ↦ B (j + 1)) m, Finset.sum_range_succ B m]
      linarith
  have htele := htele_all r
  have hcat_sum : ∑ j ∈ Finset.range r, catalan j = catalan 0 + catalanTailSum r := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hr, zero_add, catalanTailSum_def]
  have hB0 : B 0 = 1 := by simp [B]
  have hBr : B r = (2 * r).choose r := rfl
  have hc0 : catalan 0 = 1 := by simp
  omega

/-- Exact Catalan decomposition in odd dimensions:
$H_{2r+1} = 2\binom{2r}{r} + \Gamma_r$ for every $r \ge 1$. -/
theorem harperSum_two_mul_add_one {r : ℕ} (hr : 1 ≤ r) :
    harperSum (2 * r + 1) = 2 * (2 * r).choose r + catalanTailSum r := by
  rw [harperSum_succ, harperSum_two_mul hr]
  have hdiv : (2 * r) / 2 = r := by omega
  rw [hdiv]
  ring

end CatalanIdentities

section CatalanAsymptotics

private theorem catalan_pos (j : ℕ) : 0 < catalan j := by
  have h := succ_mul_catalan_eq_centralBinom j
  have hcb : 0 < j.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_pos (by omega)
  by_contra h0
  have hj0 : catalan j = 0 := by omega
  rw [hj0, mul_zero] at h
  omega

private theorem catalan_ratio_real {r : ℕ} (hr : 1 ≤ r) :
    (catalan (r - 1) : ℝ) / (catalan r : ℝ) = ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one]
  have hcb_j : ((j : ℝ) + 1) * (catalan j : ℝ) = ((2 * j).choose j : ℝ) := by
    exact_mod_cast (by rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose])
  have hcb_j1 : ((j : ℝ) + 2) * (catalan (j + 1) : ℝ) = ((2 * (j + 1)).choose (j + 1) : ℝ) := by
    exact_mod_cast (by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose])
  have hnext : ((2 * (j + 1)).choose (j + 1) : ℝ) = 2 * ((2 * j + 1).choose j : ℝ) := by
    exact_mod_cast centralBinom_succ_eq_two_mul j
  have hodd : ((j : ℝ) + 1) * ((2 * j + 1).choose j : ℝ) =
      (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
    exact_mod_cast succ_mul_choose_odd j
  have hcat_j_pos : (0 : ℝ) < catalan j := Nat.cast_pos.mpr (catalan_pos j)
  have hcat_j1_pos : (0 : ℝ) < catalan (j + 1) := Nat.cast_pos.mpr (catalan_pos (j + 1))
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2j1_pos : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hmul :
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * (catalan (j + 1) : ℝ) =
        2 * (2 * (j : ℝ) + 1) * ((j : ℝ) + 1) * (catalan j : ℝ) := by
    calc
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * (catalan (j + 1) : ℝ)
          = ((j : ℝ) + 1) * (((j : ℝ) + 2) * (catalan (j + 1) : ℝ)) := by ring
      _ = ((j : ℝ) + 1) * (2 * ((2 * j + 1).choose j : ℝ)) := by rw [hcb_j1, hnext]
      _ = 2 * (((j : ℝ) + 1) * ((2 * j + 1).choose j : ℝ)) := by ring
      _ = 2 * ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) := by rw [hodd]
      _ = 2 * (2 * (j : ℝ) + 1) * (((j : ℝ) + 1) * (catalan j : ℝ)) := by rw [← hcb_j]; ring
      _ = 2 * (2 * (j : ℝ) + 1) * ((j : ℝ) + 1) * (catalan j : ℝ) := by ring
  have hmul' :
      ((j : ℝ) + 2) * (catalan (j + 1) : ℝ) = 2 * (2 * (j : ℝ) + 1) * (catalan j : ℝ) := by
    have heq : ((j : ℝ) + 1) * (((j : ℝ) + 2) * (catalan (j + 1) : ℝ)) =
        ((j : ℝ) + 1) * (2 * (2 * (j : ℝ) + 1) * (catalan j : ℝ)) := by linarith
    exact mul_left_cancel₀ hj1_ne heq
  push_cast
  rw [div_eq_div_iff hcat_j1_pos.ne' (by linarith)]
  linarith

private theorem catalanTail_error_step {r : ℕ} (hr : 2 ≤ r) :
    let e : ℕ → ℝ := fun k ↦ (catalanTailSum k : ℝ) / (catalan (k - 1) : ℝ) - 4 / 3
    let α : ℝ := ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1))
    e (r + 1) = α * e r + 1 / (2 * (r : ℝ) - 1) := by
  intro e α
  have hr1 : 1 ≤ r := by omega
  have hcat_r_pos : (0 : ℝ) < catalan r := Nat.cast_pos.mpr (catalan_pos r)
  have hcat_rm1_pos : (0 : ℝ) < catalan (r - 1) := Nat.cast_pos.mpr (catalan_pos (r - 1))
  have hratio : (catalan (r - 1) : ℝ) / (catalan r : ℝ) = α := catalan_ratio_real hr1
  have hsum : (catalanTailSum (r + 1) : ℝ) = (catalanTailSum r : ℝ) + (catalan r : ℝ) := by
    exact_mod_cast catalanTailSum_succ hr1
  have hq :
      (catalanTailSum (r + 1) : ℝ) / (catalan r : ℝ) =
        1 + α * ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ)) := by
    rw [hsum, add_div, div_self hcat_r_pos.ne', ← hratio]
    field_simp [hcat_r_pos.ne', hcat_rm1_pos.ne']
    ring
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hshift : 4 / 3 * α - 1 / 3 = 1 / (2 * (r : ℝ) - 1) := by
    dsimp only [α]
    have hne : 2 * (r : ℝ) - 1 ≠ 0 := h2r1_pos.ne'
    calc
      4 / 3 * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1))) - 1 / 3
          = (4 * ((r : ℝ) + 1) - 2 * (2 * (r : ℝ) - 1)) / (6 * (2 * (r : ℝ) - 1)) := by
            rw [eq_div_iff (by positivity : 6 * (2 * (r : ℝ) - 1) ≠ 0)]
            have h1 : 4 / 3 * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1))) *
                (6 * (2 * (r : ℝ) - 1)) = 4 * ((r : ℝ) + 1) := by
              rw [mul_assoc,
                show ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1)) * (6 * (2 * (r : ℝ) - 1)) =
                  (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1)) * (2 * (2 * (r : ℝ) - 1))) * 3 by ring,
                div_mul_cancel₀ _ (by positivity)]
              ring
            linarith
      _ = 6 / (6 * (2 * (r : ℝ) - 1)) := by ring
      _ = 1 / (2 * (r : ℝ) - 1) := by
            rw [eq_div_iff hne, show 6 / (6 * (2 * (r : ℝ) - 1)) * (2 * (r : ℝ) - 1) =
                6 / (6 * (2 * (r : ℝ) - 1)) * (6 * (2 * (r : ℝ) - 1)) / 6 by ring,
              div_mul_cancel₀ _ (by positivity)]
            norm_num
  dsimp only [e]
  rw [Nat.add_sub_cancel, hq]
  linarith

/-- Quantitative remainder bound for the Catalan tail sum:
$|\Gamma_r / C_{r-1} - 4/3| \le 4 / r$ for every $r \ge 2$. -/
theorem catalanTailSum_div_catalan_sub_abs_le {r : ℕ} (hr : 2 ≤ r) :
    |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| ≤ 4 / (r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [catalanTailSum_two, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  | succ r hr ih =>
    have hstep := catalanTail_error_step hr
    dsimp only at hstep
    rw [Nat.add_sub_cancel] at hstep
    let α : ℝ := ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1))
    have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
    have hα_nonneg : 0 ≤ α := by positivity
    have hα_le : α ≤ 1 / 2 := by
      dsimp only [α]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have htri :
        |(catalanTailSum (r + 1) : ℝ) / (catalan r : ℝ) - 4 / 3| ≤
          α * |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| +
            1 / (2 * (r : ℝ) - 1) := by
      rw [hstep]
      calc
        |α * ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) + 1 / (2 * (r : ℝ) - 1)|
            ≤ |α * ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3)| +
                |1 / (2 * (r : ℝ) - 1)| := abs_add_le _ _
        _ = α * |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| +
              1 / (2 * (r : ℝ) - 1) := by
          rw [abs_mul, abs_of_nonneg hα_nonneg, abs_of_pos (div_pos one_pos h2r1_pos)]
    have hmul_le :
        α * |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| ≤ 1 / 2 * (4 / (r : ℝ)) := by
      calc
        α * |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3|
            ≤ α * (4 / (r : ℝ)) := mul_le_mul_of_nonneg_left ih hα_nonneg
        _ ≤ 1 / 2 * (4 / (r : ℝ)) := mul_le_mul_of_nonneg_right hα_le (by positivity)
    have hquad : 0 ≤ (3 * (r : ℝ) - 1) * ((r : ℝ) - 2) := by nlinarith
    have hcmp : 1 / 2 * (4 / (r : ℝ)) + 1 / (2 * (r : ℝ) - 1) ≤ 4 / ((r + 1 : ℕ) : ℝ) := by
      have hr_pos : (0 : ℝ) < r := by linarith
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
      push_cast
      rw [← sub_nonneg]
      have hden_pos : 0 < (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1) := by positivity
      have hid :
          4 / ((r : ℝ) + 1) - (1 / 2 * (4 / (r : ℝ)) + 1 / (2 * (r : ℝ) - 1)) =
            (3 * (r : ℝ) - 1) * ((r : ℝ) - 2) / ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) := by
        rw [eq_div_iff hden_pos.ne']
        have h1 : 4 / ((r : ℝ) + 1) * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
            4 * (r : ℝ) * (2 * (r : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff hr1_pos.ne']
          ring
        have h2 : (1 / 2 * (4 / (r : ℝ))) * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
            2 * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1) := by
          rw [show 1 / 2 * (4 / (r : ℝ)) = 2 / (r : ℝ) by ring, div_mul_eq_mul_div,
            div_eq_iff hr_pos.ne']
          ring
        have h3 : 1 / (2 * (r : ℝ) - 1) * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
            (r : ℝ) * ((r : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff h2r1_pos.ne']
          ring
        linarith [show (3 * (r : ℝ) - 1) * ((r : ℝ) - 2) =
            4 * (r : ℝ) * (2 * (r : ℝ) - 1) -
              (2 * ((r : ℝ) + 1) * (2 * (r : ℝ) - 1) + (r : ℝ) * ((r : ℝ) + 1)) by ring]
      rw [hid]
      exact div_nonneg hquad hden_pos.le
    rw [Nat.add_sub_cancel]
    linarith

/-- Ratio form of the Catalan-tail estimate:
$\Gamma_r / C_{r-1} - 4/3 = O(r^{-1})$ as $r \to \infty$. -/
theorem catalanTailSum_div_catalan_sub_isBigO :
    (fun r : ℕ ↦ (catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) =O[atTop]
      (fun r : ℕ ↦ ((r : ℝ))⁻¹) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg r)]
  calc
    |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| ≤ 4 / (r : ℝ) :=
      catalanTailSum_div_catalan_sub_abs_le hr
    _ = 4 * ((r : ℝ))⁻¹ := by ring

/-- Multiplicative form of the Catalan-tail estimate:
$\Gamma_r - \frac{4}{3} C_{r-1} = O(r^{-1} C_{r-1})$ as $r \to \infty$. -/
theorem catalanTailSum_sub_four_thirds_mul_catalan_isBigO :
    (fun r : ℕ ↦ (catalanTailSum r : ℝ) - (4 / 3 : ℝ) * (catalan (r - 1) : ℝ)) =O[atTop]
      (fun r : ℕ ↦ ((r : ℝ))⁻¹ * (catalan (r - 1) : ℝ)) := by
  have hmul := catalanTailSum_div_catalan_sub_isBigO.mul
    (isBigO_refl (fun r : ℕ ↦ (catalan (r - 1) : ℝ)) atTop)
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with r _
    have hc : (catalan (r - 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (catalan_pos (r - 1))).ne'
    field_simp [hc]
  · filter_upwards with r
    ring

end CatalanAsymptotics

end DistinctSubsetSums
