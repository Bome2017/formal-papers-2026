module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.AtomRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Section 5.3: Ratio Inequalities and Theorem 4 (`thm:pivot-with-good-cluster`)

This file formalizes Equations `eqn:atom-ratio-1a` and `eqn:atom-ratio-2a` (including the
counterexample to the literal pointwise `7/2` constant and its sharp repair) and proves
**Theorem 4** (`thm:pivot-with-good-cluster`: `pivot_with_good_cluster_on`,
`pivot_with_good_cluster`) with the exact literal ratio `2 + 7 ε' (1 + 2 ε') / (2 (1 - 2 ε')^2)`
for all `0 ≤ ε' < 1/6`.
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section RatioInequalitiesAndTheorem4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Equation `eqn:atom-ratio-1a` (L754, Appendix B.4 L1099–1104)**:
For `α ≥ 0`, `β ≥ 0`, `ε' ≥ 0`, and `p = β / (1 + α)`,
`p (1 - β + α + ε'/2) + (1 - p) β ≤ (2 + ε'/2) β`. -/
theorem atom_ratio_1 {α β ε' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε' : 0 ≤ ε') :
    let p := β / (1 + α)
    p * (1 - β + α + ε' / 2) + (1 - p) * β ≤ (2 + ε' / 2) * β := by
  intro p
  have h1pα : (0 : ℝ) < 1 + α := by linarith
  have hp_mul : p * (1 + α) = β := div_mul_cancel₀ β (ne_of_gt h1pα)
  have hp_nn : 0 ≤ p := div_nonneg hβ h1pα.le
  have hp_le : p ≤ β := div_le_self hβ (by linarith)
  have hident : p * (1 - β + α + ε' / 2) + (1 - p) * β = 2 * (1 - p) * β + (1 / 2) * p * ε' := by
    have : p * (1 - β + α + ε' / 2) = p * (1 + α) - p * β + p * (ε' / 2) := by ring
    linarith
  rw [hident]
  have h1 : 0 ≤ 2 * p * β := by positivity
  have h2 : 0 ≤ (1 / 2) * ε' * (β - p) := by nlinarith
  linarith

/-- **Case-1 counterexample to the literal pointwise ratio `2 + 7 ε' (1 + 2 ε') / (2 (1 - 2 ε')^2)`
in `eqn:atom-ratio-2a` (main.tex:759–762, Appendix B.4 L1107–1113)**:
At `ε' = 1/10`, `β = 1`, `α = 4/5`, `p = β / (1 + α) = 5/9` (satisfying `0 < ε' < 1/6`, `0 ≤ α`,
`0 ≤ β ≤ 1`, `2 β ≤ 1 + α + 2 ε'`), the literal pointwise inequality fails (`85/96 < 35/36`). -/
theorem counterexample_atom_ratio_2a_seven_halves :
    let ε' : ℝ := 1 / 10
    let β : ℝ := 1
    let α : ℝ := 4 / 5
    let p : ℝ := β / (1 + α)
    0 < ε' ∧ ε' < 1 / 6 ∧ 0 ≤ α ∧ 0 ≤ β ∧ β ≤ 1 ∧ 2 * β ≤ 1 + α + 2 * ε' ∧
      (2 + 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)) * (1 - β + p * (α - 2 * ε')) <
        p * (1 - β + α + ε' / 2) + (1 - p) * β := by
  norm_num

/-- **Repaired pointwise `eqn:atom-ratio-2a`** with the sharp factor
`9 ε' (1 + 2 ε') / (2 (1 - 4 ε' - 4 ε'^2))` (correcting both the `-4 ε' - ε'/2 = -9 ε'/2`
coefficient on L1108 and the `1 - (1 + 2 ε')^2 / 2 = (1 - 4 ε' - 4 ε'^2) / 2` denominator on
L1112–1113): holds for all `0 ≤ ε' < 1/6`, `0 ≤ α`, `β ≤ 1`, `2 β ≤ 1 + α + 2 ε'`. -/
theorem atom_ratio_2_repaired {α β ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6)
    (hα : 0 ≤ α) (hβ1 : β ≤ 1) (hexp : 2 * β ≤ 1 + α + 2 * ε') :
    let p := β / (1 + α)
    p * (1 - β + α + ε' / 2) + (1 - p) * β ≤
      (2 + 9 * ε' * (1 + 2 * ε') / (2 * (1 - 4 * ε' - 4 * ε' ^ 2))) *
        (1 - β + p * (α - 2 * ε')) := by
  intro p
  have h1pα : (0 : ℝ) < 1 + α := by linarith
  have hp_mul : p * (1 + α) = β := div_mul_cancel₀ β (ne_of_gt h1pα)
  have hp_le : p ≤ (1 + 2 * ε') / 2 := by
    rw [div_le_div_iff₀ h1pα (by norm_num)]; nlinarith
  have hp_le1 : p ≤ 1 := by linarith
  have hden : (0 : ℝ) < 1 - 4 * ε' - 4 * ε' ^ 2 := by nlinarith
  have hden0 : 1 - 4 * ε' - 4 * ε' ^ 2 ≠ 0 := ne_of_gt hden
  have hrhs_simpl : 1 - β + p * (α - 2 * ε') = 1 - p * (1 + 2 * ε') := by linarith
  have hlhs_simpl :
      p * (1 - β + α + ε' / 2) + (1 - p) * β = 2 * (1 - p) * β + (1 / 2) * p * ε' := by
    have : p * (1 - β + α + ε' / 2) = p * (1 + α) - p * β + p * (ε' / 2) := by ring
    linarith
  rw [hrhs_simpl, hlhs_simpl]
  have hcore : 0 ≤ (1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) * (1 - p * (1 + 2 * ε')) - p := by
    have hlin : (1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) *
        (1 - ((1 + 2 * ε') / 2) * (1 + 2 * ε')) - (1 + 2 * ε') / 2 = 0 := by
      rw [show (1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) *
            (1 - ((1 + 2 * ε') / 2) * (1 + 2 * ε')) =
          (1 + 2 * ε') * ((1 - 4 * ε' - 4 * ε' ^ 2) / (1 - 4 * ε' - 4 * ε' ^ 2)) / 2 by ring,
        div_self hden0]; ring
    have hcoeff : 0 ≤ (1 + 2 * ε') ^ 2 / (1 - 4 * ε' - 4 * ε' ^ 2) + 1 := by positivity
    have hdiff : ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) * (1 - p * (1 + 2 * ε')) - p) -
        ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) *
          (1 - ((1 + 2 * ε') / 2) * (1 + 2 * ε')) - (1 + 2 * ε') / 2) =
        ((1 + 2 * ε') ^ 2 / (1 - 4 * ε' - 4 * ε' ^ 2) + 1) * ((1 + 2 * ε') / 2 - p) := by ring
    have hnn := mul_nonneg hcoeff (show 0 ≤ (1 + 2 * ε') / 2 - p by linarith)
    linarith
  have h1 : 0 ≤ (9 / 2) * ε' *
      ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) * (1 - p * (1 + 2 * ε')) - p) :=
    mul_nonneg (by positivity) hcore
  have h2 : 0 ≤ (2 - 2 * β) * (1 - p) := mul_nonneg (by linarith) (by linarith)
  have hfrac : 9 * ε' * (1 + 2 * ε') / (2 * (1 - 4 * ε' - 4 * ε' ^ 2)) =
      (9 / 2) * ε' * ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2)) := by
    field_simp [hden0]
  have hrew : (2 + (9 / 2) * ε' * ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2))) *
        (1 - p * (1 + 2 * ε')) - (2 * (1 - p) * β + 1 / 2 * p * ε') =
      (9 / 2) * ε' * ((1 + 2 * ε') / (1 - 4 * ε' - 4 * ε' ^ 2) * (1 - p * (1 + 2 * ε')) - p) +
        (2 - 2 * β) * (1 - p) := by ring
  rw [hfrac]; linarith

/-- Core aggregate 3-case algebraic bound showing that on `R = C' \ K'` (where
`r = |R|/|K'| ≤ 2 ε'`, `B = ∑ β_v / |K'| ≤ min(r, ε')`, `P = ∑ p_v / |K'| ≤ min(B, (1/2 + ε') r)`),
the exact literal constant `c = 7 ε' (1 + 2 ε') / (2 (1 - 2 ε')^2)` keeps the aggregate balance
nonnegative for all `0 ≤ ε' < 1/6`. -/
private lemma aggregate_atom_residual_nonneg {ε' r B P : ℝ}
    (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6)
    (hr0 : 0 ≤ r) (hr_le : r ≤ 2 * ε')
    (hB_le_r : B ≤ r) (hB_le_ε : B ≤ ε')
    (hP_le_B : P ≤ B) (hP_le_lin : P ≤ (1 / 2 + ε') * r) :
    let c := 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)
    0 ≤ (1 - 2 * ε') * (r - B) - 2 * r * P + c * (r - P * (1 + r)) := by
  intro c
  have h1m2 : 0 < 1 - 2 * ε' := by linarith
  have h1p2 : 0 < 1 + 2 * ε' := by linarith
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hden2 : 2 * (1 - 2 * ε') ^ 2 ≠ 0 := by positivity
  -- Endpoint `a = ε'`, `P = (1/2 + ε') a`.
  have hAtA : 0 ≤ c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε' := by
    have hpoly : 0 ≤ 3 / 2 - (5 / 2) * ε' - 15 * ε' ^ 2 := by nlinarith
    have hident : c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε' =
        ε' * (1 + 2 * ε') * (3 / 2 - (5 / 2) * ε' - 15 * ε' ^ 2) / (2 * (1 - 2 * ε') ^ 2) := by
      dsimp [c]
      rw [eq_div_iff hden2, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden2]
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg (mul_nonneg hε'0 h1p2.le) hpoly) (by positivity)
  -- Endpoint `b = 2 ε' / (1 + 2 ε')`, `B = ε'`, `P = ε'`.
  set b : ℝ := 2 * ε' / (1 + 2 * ε')
  have hAtB : 0 ≤ (1 - 2 * ε') * (b - ε') - 2 * b * ε' + c * (b - ε' * (1 + b)) := by
    have hpoly : 0 ≤ 2 - 17 * ε' + 66 * ε' ^ 2 - 152 * ε' ^ 3 + 32 * ε' ^ 4 := by
      have hq1 : 0 ≤ 2 - 17 * ε' + 40 * ε' ^ 2 := by
        have : 2 - 17 * ε' + 40 * ε' ^ 2 = 40 * (ε' - 17 / 80) ^ 2 + 31 / 160 := by ring
        nlinarith [sq_nonneg (ε' - 17 / 80)]
      have hq2 : 0 ≤ 26 - 152 * ε' + 32 * ε' ^ 2 := by nlinarith
      have hsplit : 2 - 17 * ε' + 66 * ε' ^ 2 - 152 * ε' ^ 3 + 32 * ε' ^ 4 =
          (2 - 17 * ε' + 40 * ε' ^ 2) + ε' ^ 2 * (26 - 152 * ε' + 32 * ε' ^ 2) := by ring
      rw [hsplit]
      exact add_nonneg hq1 (mul_nonneg (sq_nonneg _) hq2)
    have hident : (1 - 2 * ε') * (b - ε') - 2 * b * ε' + c * (b - ε' * (1 + b)) =
        ε' * (2 - 17 * ε' + 66 * ε' ^ 2 - 152 * ε' ^ 3 + 32 * ε' ^ 4) /
          (2 * (1 + 2 * ε') * (1 - 2 * ε') ^ 2) := by
      dsimp [b, c]
      have hne1 : 1 + 2 * ε' ≠ 0 := ne_of_gt h1p2
      have hne2 : 1 - 2 * ε' ≠ 0 := ne_of_gt h1m2
      field_simp [hne1, hne2]; ring
    rw [hident]
    exact div_nonneg (mul_nonneg hε'0 hpoly) (by positivity)
  have hPcoeff : 0 ≤ 2 * r + c * (1 + r) := by positivity
  by_cases h1 : r ≤ ε'
  · have hdropB : 0 ≤ (1 - 2 * ε') * (r - B) := mul_nonneg h1m2.le (by linarith)
    have hstepP : -2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r)) ≤
        -2 * r * P + c * (r - P * (1 + r)) := by
      have : (-2 * r * P + c * (r - P * (1 + r))) -
          (-2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r))) =
          (2 * r + c * (1 + r)) * ((1 / 2 + ε') * r - P) := by ring
      nlinarith
    have hmono : r * (c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε') ≤
        -2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r)) := by
      have hdiff : (-2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r))) -
          r * (c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε') =
          r * (ε' - r) * ((1 + 2 * ε') + c * (1 / 2 + ε')) := by ring
      have hnn : 0 ≤ r * (ε' - r) * ((1 + 2 * ε') + c * (1 / 2 + ε')) :=
        mul_nonneg (mul_nonneg hr0 (by linarith)) (by positivity)
      linarith
    have hbase : 0 ≤ r * (c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε') :=
      mul_nonneg hr0 hAtA
    linarith
  · push Not at h1
    by_cases h2 : r ≤ b
    · have hstepB : (1 - 2 * ε') * (r - ε') ≤ (1 - 2 * ε') * (r - B) :=
        mul_le_mul_of_nonneg_left (by linarith) h1m2.le
      have hstepP : -2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r)) ≤
          -2 * r * P + c * (r - P * (1 + r)) := by
        have : (-2 * r * P + c * (r - P * (1 + r))) -
            (-2 * r * ((1 / 2 + ε') * r) + c * (r - ((1 / 2 + ε') * r) * (1 + r))) =
            (2 * r + c * (1 + r)) * ((1 / 2 + ε') * r - P) := by ring
        nlinarith
      let g : ℝ → ℝ := fun x ↦
        (1 - 2 * ε') * (x - ε') - 2 * x * ((1 / 2 + ε') * x) +
          c * (x - ((1 / 2 + ε') * x) * (1 + x))
      have hga : 0 ≤ g ε' := by
        have heq : g ε' = ε' * (c * (1 - (1 / 2 + ε') * (1 + ε')) - (1 + 2 * ε') * ε') := by
          dsimp [g]; ring
        rw [heq]; exact mul_nonneg hε'0 hAtA
      have hgb : 0 ≤ g b := by
        have hbp : (1 / 2 + ε') * b = ε' := by
          dsimp [b]; have hne : 1 + 2 * ε' ≠ 0 := ne_of_gt h1p2
          field_simp [hne]
        have heq : g b = (1 - 2 * ε') * (b - ε') - 2 * b * ε' + c * (b - ε' * (1 + b)) := by
          dsimp [g]; rw [hbp]
        rw [heq]; exact hAtB
      have hba : 0 < b - ε' := by linarith
      have hconc : (b - ε') * g r = (b - r) * g ε' + (r - ε') * g b +
          (b - ε') * (r - ε') * (b - r) * ((1 + 2 * ε') + c * (1 / 2 + ε')) := by
        dsimp [g]; ring
      have hgr_nn : 0 ≤ g r := by
        have hprod : 0 ≤ (b - ε') * g r := by
          rw [hconc]
          exact add_nonneg (add_nonneg (mul_nonneg (by linarith) hga)
              (mul_nonneg (by linarith) hgb))
            (mul_nonneg (mul_nonneg (mul_nonneg hba.le (by linarith)) (by linarith))
              (by positivity))
        exact nonneg_of_mul_nonneg_right hprod hba
      dsimp [g] at hgr_nn; linarith
    · push Not at h2
      have hP_le_ε : P ≤ ε' := hP_le_B.trans hB_le_ε
      have hstepB : (1 - 2 * ε') * (r - ε') ≤ (1 - 2 * ε') * (r - B) :=
        mul_le_mul_of_nonneg_left (by linarith) h1m2.le
      have hstepP : -2 * r * ε' + c * (r - ε' * (1 + r)) ≤ -2 * r * P + c * (r - P * (1 + r)) := by
        have : (-2 * r * P + c * (r - P * (1 + r))) - (-2 * r * ε' + c * (r - ε' * (1 + r))) =
            (2 * r + c * (1 + r)) * (ε' - P) := by ring
        nlinarith
      have hlin : ((1 - 2 * ε') * (r - ε') - 2 * r * ε' + c * (r - ε' * (1 + r))) -
          ((1 - 2 * ε') * (b - ε') - 2 * b * ε' + c * (b - ε' * (1 + b))) =
          ((1 - 4 * ε') + c * (1 - ε')) * (r - b) := by ring
      have hslope : 0 ≤ (1 - 4 * ε') + c * (1 - ε') := by nlinarith
      have hdiff_nn : 0 ≤ ((1 - 4 * ε') + c * (1 - ε')) * (r - b) :=
        mul_nonneg hslope (by linarith)
      linarith

omit [Fintype V] in
/-- Helper: double-sum of `-(p u + p v)` over ordered adjacent pairs in `A × A`. -/
private lemma sum_neg_edges_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    {S A : Finset V} (hAS : A ⊆ S) (p : V → ℝ) :
    ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then -(p u + p v) else 0) =
      -2 * ∑ u ∈ A, p u * (#((closedNeighborOn G S u ∩ A).erase u) : ℝ) := by
  have hsplit : ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then -(p u + p v) else 0) =
      -(∑ u ∈ A, ∑ v ∈ A, if u ≠ v ∧ G.Adj u v then p u else 0) -
        (∑ u ∈ A, ∑ v ∈ A, if u ≠ v ∧ G.Adj u v then p v else 0) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  have hsymm : ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then p v else 0) =
      ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then p u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have : (v ≠ u ∧ G.Adj v u) ↔ (u ≠ v ∧ G.Adj u v) :=
      ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    simp only [this]
  rw [hsplit, hsymm]
  have hcard : ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then p u else 0) =
      ∑ u ∈ A, p u * (#((closedNeighborOn G S u ∩ A).erase u) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hrow : ∑ v ∈ A, (if u ≠ v ∧ G.Adj u v then p u else 0) =
        p u * ∑ v ∈ A, if v ∈ (closedNeighborOn G S u ∩ A).erase u then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hvA ↦ ?_
      have hmem : v ∈ (closedNeighborOn G S u ∩ A).erase u ↔ u ≠ v ∧ G.Adj u v := by
        simp only [Finset.mem_erase, Finset.mem_inter, mem_closedNeighborOn, hvA,
          hAS hvA, true_and, and_true]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, ne_comm]
      by_cases h : u ≠ v ∧ G.Adj u v <;> simp [hmem, h]
    rw [hrow, Finset.sum_boole]
    have hs : A.filter (· ∈ (closedNeighborOn G S u ∩ A).erase u) =
        (closedNeighborOn G S u ∩ A).erase u := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
    rw [hs]
  rw [hcard]; ring

omit [Fintype V] in
/-- Nonnegativity of the `O`-charged terms in Theorem 4. -/
private lemma atom_charging_O_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' C' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty) (hC'S : C' ⊆ S) (hK'C' : K' ⊆ C')
    {ε' c : ℝ} (hε'0 : 0 ≤ ε') (hc_ge : ε' ≤ c)
    (hcross : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2) :
    let R := C' \ K'
    let O := S \ C'
    let p := atomEffProb G S K'
    0 ≤ 2 * (∑ v ∈ O, ((2 + c) * betaParamOn G S K' v -
          (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ)) -
        2 * (∑ v ∈ O, p v * (#(closedNeighborOn G S v ∩ R) : ℝ)) -
        2 * (∑ v ∈ O, p v * (∑ u ∈ R, p u)) -
        2 * (∑ v ∈ O, p v * (#((closedNeighborOn G S v ∩ O).erase v) : ℝ)) -
        (∑ v ∈ O, p v * (∑ w ∈ O, p w)) := by
  intro R O p
  have hRO_eq : R ∪ O = S \ K' := by
    ext x; simp only [R, O, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxC', hxK'⟩ | ⟨hxS, hxC'⟩)
      · exact ⟨hC'S hxC', hxK'⟩
      · exact ⟨hxS, fun hxK' ↦ hxC' (hK'C' hxK')⟩
    · rintro ⟨hxS, hxK'⟩
      by_cases hxC' : x ∈ C'
      · exact Or.inl ⟨hxC', hxK'⟩
      · exact Or.inr ⟨hxS, hxC'⟩
  have hdisj_RO : Disjoint R O :=
    Finset.disjoint_left.mpr fun x hxR hxO ↦ (Finset.mem_sdiff.mp hxO).2 (Finset.mem_sdiff.mp hxR).1
  have hp_out : ∀ v ∈ S \ K', p v = atomIncludeProbOn G S K' v := fun v hv ↦
    atomEffProb_of_mem_sdiff G hv
  have hsum_p_all : ∑ v ∈ S \ K', p v ≤ ε' * (#K' : ℝ) := by
    rw [show ∑ v ∈ S \ K', p v = ∑ v ∈ S \ K', atomIncludeProbOn G S K' v from
      Finset.sum_congr rfl fun v hv ↦ hp_out v hv]
    exact (Finset.sum_le_sum fun v _ ↦ atomIncludeProbOn_le_beta G S K' v).trans
      (sum_beta_le_eps_card G hK'S hKne hcross)
  have hcombine :
      2 * (∑ v ∈ O, ((2 + c) * betaParamOn G S K' v -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ)) -
      2 * (∑ v ∈ O, p v * (#(closedNeighborOn G S v ∩ R) : ℝ)) -
      2 * (∑ v ∈ O, p v * (∑ u ∈ R, p u)) -
      2 * (∑ v ∈ O, p v * (#((closedNeighborOn G S v ∩ O).erase v) : ℝ)) -
      (∑ v ∈ O, p v * (∑ w ∈ O, p w)) =
      ∑ v ∈ O, (2 * (((2 + c) * betaParamOn G S K' v -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ) -
        p v * ((#(closedNeighborOn G S v ∩ R) : ℝ) +
          (#((closedNeighborOn G S v ∩ O).erase v) : ℝ))) -
        p v * (2 * (∑ u ∈ R, p u) + (∑ w ∈ O, p w))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hcombine]
  refine Finset.sum_nonneg fun v hvO ↦ ?_
  have hvSK' : v ∈ S \ K' := hRO_eq ▸ Finset.mem_union_right _ hvO
  have hpv_eq : p v = atomIncludeProbOn G S K' v := hp_out v hvSK'
  have hpv_nn : 0 ≤ p v := hpv_eq ▸ atomIncludeProbOn_nonneg G S K' v
  have hβ_nn : 0 ≤ betaParamOn G S K' v := betaParamOn_nonneg G S K' v
  have hpv_le_β : p v ≤ betaParamOn G S K' v := hpv_eq ▸ atomIncludeProbOn_le_beta G S K' v
  have hpv_mul : p v * (1 + alphaParamOn G S K' v) = betaParamOn G S K' v :=
    hpv_eq ▸ atomIncludeProbOn_mul_one_add_alpha G S K' v
  have hdeg_le : (#(closedNeighborOn G S v ∩ R) : ℝ) +
      (#((closedNeighborOn G S v ∩ O).erase v) : ℝ) ≤ alphaParamOn G S K' v * (#K' : ℝ) := by
    have hdisj : Disjoint (closedNeighborOn G S v ∩ R) ((closedNeighborOn G S v ∩ O).erase v) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Finset.disjoint_left.mp hdisj_RO (Finset.mem_inter.mp hx1).2
          (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).2
    have hsub : (closedNeighborOn G S v ∩ R) ∪ ((closedNeighborOn G S v ∩ O).erase v) ⊆
        closedNeighborOn G S v \ K' := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx1).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2⟩
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).1,
          fun hxK' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).2).2
            (hK'C' hxK')⟩
    rw [alphaParamOn_mul_card G S hKne v, ← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hPsum : 2 * (∑ u ∈ R, p u) + (∑ w ∈ O, p w) ≤ 2 * ε' * (#K' : ℝ) := by
    have hRO_sum : (∑ u ∈ R, p u) + (∑ w ∈ O, p w) = ∑ x ∈ S \ K', p x := by
      rw [← Finset.sum_union hdisj_RO, hRO_eq]
    have hO_nn : 0 ≤ ∑ w ∈ O, p w := Finset.sum_nonneg fun w hw ↦ by
      rw [hp_out w (hRO_eq ▸ Finset.mem_union_right _ hw)]
      exact atomIncludeProbOn_nonneg G S K' w
    linarith
  have h1 := mul_le_mul_of_nonneg_left hdeg_le hpv_nn
  have h2 := mul_le_mul_of_nonneg_left hPsum hpv_nn
  have hK'nn : (0 : ℝ) ≤ (#K' : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ 2 * p v * betaParamOn G S K' v := by positivity
  have h4 : 0 ≤ c * betaParamOn G S K' v - p v * ε' := by nlinarith
  have hpa : p v * alphaParamOn G S K' v = betaParamOn G S K' v - p v := by linarith
  have hsimpl :
      2 * (((2 + c) * betaParamOn G S K' v -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ) -
        p v * (alphaParamOn G S K' v * (#K' : ℝ))) - p v * (2 * ε' * (#K' : ℝ)) =
      2 * (2 * p v * betaParamOn G S K' v + (c * betaParamOn G S K' v - p v * ε')) * (#K' : ℝ) := by
    have : p v * (alphaParamOn G S K' v * (#K' : ℝ)) =
        (betaParamOn G S K' v - p v) * (#K' : ℝ) := by
      rw [← mul_assoc, hpa]
    rw [this]; ring
  have hnn : 0 ≤ 2 * (2 * p v * betaParamOn G S K' v + (c * betaParamOn G S K' v - p v * ε')) *
      (#K' : ℝ) := mul_nonneg (by linarith) hK'nn
  linarith

omit [Fintype V] in
/-- Nonnegativity of the `R`-charged terms in Theorem 4 via `aggregate_atom_residual_nonneg`. -/
private lemma atom_charging_R_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' C' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty) (hC'S : C' ⊆ S) (hK'C' : K' ⊆ C')
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6)
    (hstop : ∀ v ∈ S \ K', 2 * betaParamOn G S K' v ≤ 1 + alphaParamOn G S K' v + 2 * ε')
    (hcross : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2)
    (hC'sdiff : (#(C' \ K') : ℝ) ≤ 2 * ε' * (#K' : ℝ)) :
    let R := C' \ K'
    let O := S \ C'
    let p := atomEffProb G S K'
    let c := 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)
    0 ≤ 2 * (∑ v ∈ R, ((2 + c) * (1 - betaParamOn G S K' v) -
          (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ)) +
        2 * (∑ u ∈ R, (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ)) -
        2 * (∑ u ∈ R, p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ)) := by
  intro R O p c
  have hK'pos : (0 : ℝ) < (#K' : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hdisj_RO : Disjoint R O :=
    Finset.disjoint_left.mpr fun x hxR hxO ↦ (Finset.mem_sdiff.mp hxO).2 (Finset.mem_sdiff.mp hxR).1
  have hRsub : R ⊆ S \ K' := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hC'S (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hp_out : ∀ v ∈ S \ K', p v = atomIncludeProbOn G S K' v := fun v hv ↦
    atomEffProb_of_mem_sdiff G hv
  have hcombine :
      2 * (∑ v ∈ R, ((2 + c) * (1 - betaParamOn G S K' v) -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ)) +
      2 * (∑ u ∈ R, (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ)) -
      2 * (∑ u ∈ R, p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ)) =
      2 * ∑ u ∈ R, (((2 + c) * (1 - betaParamOn G S K' u) -
        (p u * (1 - betaParamOn G S K' u) + (1 - p u) * betaParamOn G S K' u)) * (#K' : ℝ) +
        (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) -
        p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ)) := by
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hcombine]
  set r : ℝ := (#R : ℝ) / (#K' : ℝ)
  set B : ℝ := (∑ u ∈ R, betaParamOn G S K' u) / (#K' : ℝ)
  set Psum : ℝ := (∑ u ∈ R, p u) / (#K' : ℝ)
  have hper : ∀ u ∈ R,
      ((1 - 2 * ε') * (1 - betaParamOn G S K' u) - 2 * r * p u +
        c * (1 - p u * (1 + r))) * (#K' : ℝ) ≤
      ((2 + c) * (1 - betaParamOn G S K' u) -
        (p u * (1 - betaParamOn G S K' u) + (1 - p u) * betaParamOn G S K' u)) * (#K' : ℝ) +
        (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) -
        p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ) := by
    intro u huR
    have huSK' : u ∈ S \ K' := hRsub huR
    have hpu_eq : p u = atomIncludeProbOn G S K' u := hp_out u huSK'
    have hpu_nn : 0 ≤ p u := hpu_eq ▸ atomIncludeProbOn_nonneg G S K' u
    have hβ_le1 : betaParamOn G S K' u ≤ 1 := betaParamOn_le_one G S hKne u
    have hpu_mul : p u * (1 + alphaParamOn G S K' u) = betaParamOn G S K' u :=
      hpu_eq ▸ atomIncludeProbOn_mul_one_add_alpha G S K' u
    have hpu_ub : p u ≤ 1 / 2 + ε' := by
      have hst := hstop u huSK'
      have hα_nn := alphaParamOn_nonneg G S K' u
      nlinarith
    have hdisj_NO : Disjoint (closedNeighborOn G S u ∩ O) ((closedNeighborOn G S u ∩ R).erase u) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Finset.disjoint_left.mp hdisj_RO (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).2
          (Finset.mem_inter.mp hx1).2
    have hsub_tot : (closedNeighborOn G S u ∩ O) ∪ ((closedNeighborOn G S u ∩ R).erase u) ⊆
        closedNeighborOn G S u \ K' := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx1).1,
          fun hxK' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (hK'C' hxK')⟩
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).2).2⟩
    have hsum_deg : (#(closedNeighborOn G S u ∩ O) : ℝ) +
        (#((closedNeighborOn G S u ∩ R).erase u) : ℝ) ≤ alphaParamOn G S K' u * (#K' : ℝ) := by
      rw [alphaParamOn_mul_card G S hKne u, ← Nat.cast_add,
        ← Finset.card_union_of_disjoint hdisj_NO]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub_tot)
    have hNO_lb :
        (alphaParamOn G S K' u - r) * (#K' : ℝ) ≤ (#(closedNeighborOn G S u ∩ O) : ℝ) := by
      have hsub : closedNeighborOn G S u \ K' ⊆ (closedNeighborOn G S u ∩ O) ∪ R := by
        intro x hx
        obtain ⟨hxN, hxK'⟩ := Finset.mem_sdiff.mp hx
        have hxS := closedNeighborOn_subset hxN
        by_cases hxC' : x ∈ C'
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxC', hxK'⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hxN, Finset.mem_sdiff.mpr ⟨hxS, hxC'⟩⟩)
      have hle : (#(closedNeighborOn G S u \ K') : ℝ) ≤
          (#(closedNeighborOn G S u ∩ O) : ℝ) + (#R : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hα := (alphaParamOn_mul_card G S hKne u).symm
      have hr_eq : r * (#K' : ℝ) = (#R : ℝ) := div_mul_cancel₀ _ (ne_of_gt hK'pos)
      linarith
    have hcomb_edge :
        (2 + c) * p u * ((alphaParamOn G S K' u - r) * (#K' : ℝ)) -
          p u * (alphaParamOn G S K' u * (#K' : ℝ)) ≤
        (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) -
          p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ) := by
      have hrew : (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) -
          p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ) =
          (2 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) -
            p u * ((#(closedNeighborOn G S u ∩ O) : ℝ) +
              (#((closedNeighborOn G S u ∩ R).erase u) : ℝ)) := by ring
      rw [hrew]
      have hA := mul_le_mul_of_nonneg_left hNO_lb (show 0 ≤ (2 + c) * p u by positivity)
      have hB := mul_le_mul_of_nonneg_left hsum_deg hpu_nn
      linarith
    have h2m : (1 - 2 * ε') * (1 - betaParamOn G S K' u) ≤
        2 * (1 - betaParamOn G S K' u) * (1 - p u) := by
      have h1mp : 1 / 2 - ε' ≤ 1 - p u := by linarith
      nlinarith
    have hpa : p u * alphaParamOn G S K' u = betaParamOn G S K' u - p u := by linarith
    have hident :
        ((2 + c) * (1 - betaParamOn G S K' u) -
          (p u * (1 - betaParamOn G S K' u) + (1 - p u) * betaParamOn G S K' u)) * (#K' : ℝ) +
          (2 + c) * p u * ((alphaParamOn G S K' u - r) * (#K' : ℝ)) -
          p u * (alphaParamOn G S K' u * (#K' : ℝ)) =
        (2 * (1 - betaParamOn G S K' u) * (1 - p u) - 2 * r * p u +
          c * (1 - p u * (1 + r))) * (#K' : ℝ) := by
      have h1 : p u * (alphaParamOn G S K' u * (#K' : ℝ)) =
          (betaParamOn G S K' u - p u) * (#K' : ℝ) := by rw [← mul_assoc, hpa]
      have h2 : (2 + c) * p u * ((alphaParamOn G S K' u - r) * (#K' : ℝ)) =
          (2 + c) * (betaParamOn G S K' u - p u - r * p u) * (#K' : ℝ) := by
        have : p u * (alphaParamOn G S K' u - r) = betaParamOn G S K' u - p u - r * p u := by
          linarith
        rw [mul_assoc, ← mul_assoc (p u), this]; ring
      rw [h1, h2]; ring
    have hmulK : ((1 - 2 * ε') * (1 - betaParamOn G S K' u) - 2 * r * p u +
          c * (1 - p u * (1 + r))) * (#K' : ℝ) ≤
        (2 * (1 - betaParamOn G S K' u) * (1 - p u) - 2 * r * p u +
          c * (1 - p u * (1 + r))) * (#K' : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hK'pos.le
    linarith
  have hagg : 0 ≤ (1 - 2 * ε') * (r - B) - 2 * r * Psum + c * (r - Psum * (1 + r)) := by
    refine aggregate_atom_residual_nonneg hε'0 hε'
      (div_nonneg (Nat.cast_nonneg _) hK'pos.le)
      ((div_le_iff₀ hK'pos).mpr (by linarith)) ?_ ?_ ?_ ?_
    · dsimp [B, r]; refine div_le_div_of_nonneg_right ?_ hK'pos.le
      calc
        ∑ u ∈ R, betaParamOn G S K' u ≤ ∑ _u ∈ R, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ betaParamOn_le_one G S hKne u
        _ = (#R : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    · dsimp [B]; rw [div_le_iff₀ hK'pos]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hRsub fun v _ _ ↦
        betaParamOn_nonneg G S K' v).trans (sum_beta_le_eps_card G hK'S hKne hcross)
    · dsimp [Psum, B]; refine div_le_div_of_nonneg_right ?_ hK'pos.le
      refine Finset.sum_le_sum fun u huR ↦ ?_
      rw [hp_out u (hRsub huR)]; exact atomIncludeProbOn_le_beta G S K' u
    · dsimp [Psum, r]; rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hK'pos.le
      calc
        ∑ u ∈ R, p u ≤ ∑ _u ∈ R, (1 / 2 + ε') := by
          refine Finset.sum_le_sum fun u huR ↦ ?_
          have huSK' : u ∈ S \ K' := hRsub huR
          have hst := hstop u huSK'
          have hpu_mul : p u * (1 + alphaParamOn G S K' u) = betaParamOn G S K' u :=
            hp_out u huSK' ▸ atomIncludeProbOn_mul_one_add_alpha G S K' u
          have hα_nn := alphaParamOn_nonneg G S K' u
          nlinarith
        _ = (1 / 2 + ε') * (#R : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_per :
      ((1 - 2 * ε') * (r - B) - 2 * r * Psum + c * (r - Psum * (1 + r))) * (#K' : ℝ) ^ 2 =
      ∑ u ∈ R, ((1 - 2 * ε') * (1 - betaParamOn G S K' u) - 2 * r * p u +
        c * (1 - p u * (1 + r))) * (#K' : ℝ) := by
    have h1 : ∑ u ∈ R, (1 - betaParamOn G S K' u) = (r - B) * (#K' : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hr : r * (#K' : ℝ) = (#R : ℝ) := div_mul_cancel₀ _ (ne_of_gt hK'pos)
      have hB : B * (#K' : ℝ) = ∑ u ∈ R, betaParamOn G S K' u := div_mul_cancel₀ _ (ne_of_gt hK'pos)
      linarith
    have h2 : ∑ u ∈ R, p u = Psum * (#K' : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hK'pos)).symm
    have h3 : ∑ u ∈ R, (1 - p u * (1 + r)) = (r - Psum * (1 + r)) * (#K' : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul, h2]
      have hr : r * (#K' : ℝ) = (#R : ℝ) := div_mul_cancel₀ _ (ne_of_gt hK'pos)
      linarith
    rw [← Finset.sum_mul]
    have h5 : ∑ u ∈ R, ((1 - 2 * ε') * (1 - betaParamOn G S K' u) - 2 * r * p u +
          c * (1 - p u * (1 + r))) =
        (1 - 2 * ε') * (∑ u ∈ R, (1 - betaParamOn G S K' u)) -
          2 * r * (∑ u ∈ R, p u) + c * (∑ u ∈ R, (1 - p u * (1 + r))) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
    rw [h5, h1, h2, h3]; ring
  have hge0 : 0 ≤ ∑ u ∈ R, ((1 - 2 * ε') * (1 - betaParamOn G S K' u) - 2 * r * p u +
      c * (1 - p u * (1 + r))) * (#K' : ℝ) := by
    rw [← hsum_per]; exact mul_nonneg hagg (sq_nonneg _)
  have hle := Finset.sum_le_sum hper
  linarith

/-- **Theorem 4 (`thm:pivot-with-good-cluster`, L196 / L764)** on any active vertex set `S`:
Given a nonempty `ε'`-good cluster `K ⊆ S` with `0 ≤ ε' < 1/6`, `atomRoundPMFOn G S ε' K` produces
a cluster `C ⊆ S` (containing `K`) with exact literal expected step ratio
`E[ALG_t] ≤ (2 + 7 ε' (1 + 2 ε') / (2 (1 - 2 ε')^2)) * E[OPT_t]`
and work `atomStepWorkOn G S ε' K ≤ ∑_{v ∈ C} d_S(v)` for every `C` in its support. -/
theorem pivot_with_good_cluster_on (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6) (hgood : IsGoodClusterOn G S ε' K) :
    expectedAtomAlgCostOn G S ε' K ≤
      (2 + 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)) *
        expectedAtomOptDecrOn G S ε' K ∧
    (∀ C ∈ (atomRoundPMFOn G S ε' K).support,
      C.Nonempty ∧ C ⊆ S ∧ atomStepWorkOn G S ε' K ≤ ∑ v ∈ C, closedDegreeOn G S v) := by
  refine ⟨?_, fun C hC ↦ atomRoundPMFOn_valid G hKS hKne hε'0 hε' hgood hC⟩
  obtain ⟨P, hopt, _⟩ := exists_isOptimalClusteringOn G S
  set K' := expandAtomOn G S ε' K
  obtain ⟨hKK', hK'S, hstop, ⟨C', hC', hK'C'⟩, hcross⟩ :=
    atom_expansion_spec G hKS hKne hε'0 hε' hgood hopt
  have hK'ne : K'.Nonempty := hKne.mono hKK'
  have hC'sdiff : (#(C' \ K') : ℝ) ≤ 2 * ε' * (#K' : ℝ) :=
    opt_cluster_sdiff_le_of_cross_edges G hK'ne hopt hC' hK'C' hcross
  set c : ℝ := 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)
  have h1m2 : 0 < 1 - 2 * ε' := by linarith
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hc_ge_ε' : ε' ≤ c := by
    have h1 : 2 * (1 - 2 * ε') ^ 2 ≤ 7 * (1 + 2 * ε') := by nlinarith
    have hnum : ε' * (2 * (1 - 2 * ε') ^ 2) ≤ 7 * ε' * (1 + 2 * ε') := by
      have := mul_le_mul_of_nonneg_left h1 hε'0; linarith
    dsimp [c]; rw [le_div_iff₀ (by positivity)]; exact hnum
  rw [expectedAtomAlgCostOn_eq, expectedAtomOptDecrOn_eq]
  have h2alg := two_mul_expected_alg_eq G hK'ne (S := S)
  have h2opt := two_mul_expected_opt_ge G hK'ne hopt
  set R := C' \ K'
  set O := S \ C'
  have hC'S : C' ⊆ S := P.subset hC'
  have hRS : R ⊆ S := sdiff_subset.trans hC'S
  have hOS : O ⊆ S := sdiff_subset
  have hdisj_K'R : Disjoint K' R := disjoint_sdiff_self_right
  have hK'R_eq : K' ∪ R = C' := Finset.union_sdiff_of_subset hK'C'
  have hdisj_C'O : Disjoint (K' ∪ R) O := hK'R_eq ▸ disjoint_sdiff_self_right
  have hC'O_eq : (K' ∪ R) ∪ O = S := hK'R_eq ▸ Finset.union_sdiff_of_subset hC'S
  have hdisj_RO : Disjoint R O :=
    Finset.disjoint_left.mpr fun x hxR hxO ↦ (Finset.mem_sdiff.mp hxO).2 (Finset.mem_sdiff.mp hxR).1
  let p := atomEffProb G S K'
  let a : V → V → ℝ := fun u v ↦ if u ≠ v then
    if G.Adj u v then p u * (1 - p v) + (1 - p u) * p v else p u * p v else 0
  let l : V → V → ℝ := fun u v ↦
    if pairDisagree G P u v then p u + p v - p u * p v else 0
  let d : V → V → ℝ := fun u v ↦ (2 + c) * l u v - a u v
  suffices hsum_d : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, d u v by
    have hrew : ∑ u ∈ S, ∑ v ∈ S, d u v =
        (2 + c) * (∑ u ∈ S, ∑ v ∈ S, l u v) - (∑ u ∈ S, ∑ v ∈ S, a u v) := by
      simp_rw [d, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul : (2 + c) * (∑ u ∈ S, ∑ v ∈ S, l u v) ≤
        (2 + c) * (2 * ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal *
          (stepOptDecrOn G S C : ℝ)) := mul_le_mul_of_nonneg_left h2opt (by linarith)
    linarith
  have hd_symm : ∀ u v, d u v = d v u := fun u v ↦ by
    dsimp [d, l, a]
    have hpd : pairDisagree G P u v ↔ pairDisagree G P v u := ⟨pairDisagree_symm, pairDisagree_symm⟩
    by_cases huv : u = v
    · subst huv; simp [not_pairDisagree_self]
    · have hvu : v ≠ u := Ne.symm huv
      have hadj : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
      by_cases h : G.Adj u v <;> simp only [hpd, huv, hvu, hadj, h, ↓reduceIte] <;>
        split_ifs <;> ring
  have hp_K' : ∀ u ∈ K', p u = 1 := fun u hu ↦ atomEffProb_of_mem G hu
  have hp_nn : ∀ v ∈ S, 0 ≤ p v := fun v hv ↦ by
    by_cases h : v ∈ K'
    · rw [hp_K' v h]; norm_num
    · dsimp [p]; rw [atomEffProb_of_mem_sdiff G (Finset.mem_sdiff.mpr ⟨hv, h⟩)]
      exact atomIncludeProbOn_nonneg G S K' v
  have hp_le1 : ∀ v ∈ S, p v ≤ 1 := fun v hv ↦ by
    by_cases h : v ∈ K'
    · rw [hp_K' v h]
    · dsimp [p]; rw [atomEffProb_of_mem_sdiff G (Finset.mem_sdiff.mpr ⟨hv, h⟩)]
      exact atomIncludeProbOn_le_one G S hK'ne v
  rw [sum_three_blocks hdisj_K'R hdisj_C'O hC'O_eq d hd_symm]
  -- 1. `K' × K'`.
  have hKK_nn : 0 ≤ ∑ u ∈ K', ∑ v ∈ K', d u v := by
    refine Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have hsame : P.part u = P.part v := by
      rw [P.part_eq_of_mem hC' (hK'C' hu), P.part_eq_of_mem hC' (hK'C' hv)]
    dsimp [d, l, a]; rw [hp_K' u hu, hp_K' v hv]
    by_cases huv : u = v
    · subst huv; simp [not_pairDisagree_self]
    · by_cases hadj : G.Adj u v
      · simp [pairDisagree_iff, huv, hsame, hadj]
      · simp [pairDisagree_iff, huv, hsame, hadj]; linarith
  -- 2. `O × K'`.
  have hOK_eq : ∑ v ∈ O, ∑ u ∈ K', d v u =
      ∑ v ∈ O, ((2 + c) * betaParamOn G S K' v -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ) := by
    refine Finset.sum_congr rfl fun v hvO ↦ ?_
    obtain ⟨hvS, hvC'⟩ := Finset.mem_sdiff.mp hvO
    have hrow : ∑ u ∈ K', d v u =
        ((2 + c) - (1 - p v)) * (#(closedNeighborOn G S v ∩ K') : ℝ) -
          p v * (#(K' \ closedNeighborOn G S v) : ℝ) := by
      have h1 : ∀ u ∈ K', d v u =
          ((2 + c) - (1 - p v)) * (if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0) -
            p v * (if u ∉ closedNeighborOn G S v then (1 : ℝ) else 0) := by
        intro u hu
        have huS : u ∈ S := hK'S hu
        have hvu : v ≠ u := fun h ↦ hvC' (h ▸ hK'C' hu)
        have hdiff : P.part v ≠ P.part u := by
          rw [P.part_eq_of_mem hC' (hK'C' hu)]; exact fun heq ↦ hvC' (heq ▸ P.mem_part hvS)
        have hmemN : u ∈ closedNeighborOn G S v ↔ G.Adj v u := by
          rw [mem_closedNeighborOn]; simp [huS, Ne.symm hvu]
        dsimp [d, l, a]; rw [hp_K' u hu]
        by_cases hadj : G.Adj v u
        · have hpd : pairDisagree G P v u := ⟨hvu, Or.inl ⟨hadj, hdiff⟩⟩
          simp only [hpd, hvu, hadj, hmemN, not_true_eq_false, not_false_eq_true, ↓reduceIte]; ring
        · have hnpd : ¬ pairDisagree G P v u := by
            rintro ⟨_, ⟨h, _⟩ | ⟨_, heq⟩⟩
            · exact hadj h
            · exact hdiff heq
          simp only [hnpd, hvu, hadj, hmemN, not_false_eq_true, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
      have hs1 : K'.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K' := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      have hs2 : K'.filter (· ∉ closedNeighborOn G S v) = K' \ closedNeighborOn G S v := by
        ext u; simp [Finset.mem_filter, Finset.mem_sdiff]
      rw [hs1, hs2]
    rw [hrow]
    have hKpart : (#(K' \ closedNeighborOn G S v) : ℝ) +
        (#(closedNeighborOn G S v ∩ K') : ℝ) = (#K' : ℝ) := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter K' (closedNeighborOn G S v)
    have hβ := (betaParamOn_mul_card G S hK'ne v).symm
    have hnon : (#(K' \ closedNeighborOn G S v) : ℝ) = (1 - betaParamOn G S K' v) * (#K' : ℝ) := by
      linarith
    rw [hnon, hβ]; ring
  -- 3. `R × K'`.
  have hRK_eq : ∑ v ∈ R, ∑ u ∈ K', d v u =
      ∑ v ∈ R, ((2 + c) * (1 - betaParamOn G S K' v) -
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v)) * (#K' : ℝ) := by
    refine Finset.sum_congr rfl fun v hvR ↦ ?_
    obtain ⟨hvC', hvK'⟩ := Finset.mem_sdiff.mp hvR
    have hrow : ∑ u ∈ K', d v u =
        ((2 + c) - p v) * (#(K' \ closedNeighborOn G S v) : ℝ) -
          (1 - p v) * (#(closedNeighborOn G S v ∩ K') : ℝ) := by
      have h1 : ∀ u ∈ K', d v u =
          ((2 + c) - p v) * (if u ∉ closedNeighborOn G S v then (1 : ℝ) else 0) -
            (1 - p v) * (if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0) := by
        intro u hu
        have huS : u ∈ S := hK'S hu
        have hvu : v ≠ u := fun h ↦ hvK' (h ▸ hu)
        have hsame : P.part v = P.part u := by
          rw [P.part_eq_of_mem hC' hvC', P.part_eq_of_mem hC' (hK'C' hu)]
        have hmemN : u ∈ closedNeighborOn G S v ↔ G.Adj v u := by
          rw [mem_closedNeighborOn]; simp [huS, Ne.symm hvu]
        dsimp [d, l, a]; rw [hp_K' u hu]
        by_cases hadj : G.Adj v u
        · have hnpd : ¬ pairDisagree G P v u := by
            rintro ⟨_, ⟨_, hne⟩ | ⟨hna, _⟩⟩
            · exact hne hsame
            · exact hna hadj
          simp only [hnpd, hvu, hadj, hmemN, not_true_eq_false, not_false_eq_true, ↓reduceIte]; ring
        · have hpd : pairDisagree G P v u := ⟨hvu, Or.inr ⟨hadj, hsame⟩⟩
          simp only [hpd, hvu, hadj, hmemN, not_false_eq_true, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
      have hs1 : K'.filter (· ∉ closedNeighborOn G S v) = K' \ closedNeighborOn G S v := by
        ext u; simp [Finset.mem_filter, Finset.mem_sdiff]
      have hs2 : K'.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K' := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs1, hs2]
    rw [hrow]
    have hKpart : (#(K' \ closedNeighborOn G S v) : ℝ) +
        (#(closedNeighborOn G S v ∩ K') : ℝ) = (#K' : ℝ) := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter K' (closedNeighborOn G S v)
    have hβ := (betaParamOn_mul_card G S hK'ne v).symm
    have hnon : (#(K' \ closedNeighborOn G S v) : ℝ) = (1 - betaParamOn G S K' v) * (#K' : ℝ) := by
      linarith
    rw [hnon, hβ]; ring
  -- 4. `R × O`.
  have hRO_ge :
      (∑ u ∈ R, (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ)) -
      (∑ v ∈ O, p v * (#(closedNeighborOn G S v ∩ R) : ℝ)) -
      (∑ v ∈ O, p v * (∑ u ∈ R, p u)) ≤
      ∑ u ∈ R, ∑ v ∈ O, d u v := by
    have hpt : ∀ u ∈ R, ∀ v ∈ O,
        (if G.Adj u v then (1 + c) * p u else 0) - (if G.Adj u v then p v else 0) - p u * p v ≤
        d u v := by
      intro u huR v hvO
      have huS := hRS huR; have hvS := hOS hvO
      have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_RO huR (h ▸ hvO)
      have hdiff : P.part u ≠ P.part v := by
        rw [P.part_eq_of_mem hC' (Finset.mem_sdiff.mp huR).1]
        exact fun heq ↦ (Finset.mem_sdiff.mp hvO).2 (heq ▸ P.mem_part hvS)
      have hu0 := hp_nn u huS; have hv0 := hp_nn v hvS
      have hu1 := hp_le1 u huS; have hv1 := hp_le1 v hvS
      dsimp [d, l, a]
      by_cases hadj : G.Adj u v
      · have hpd : pairDisagree G P u v := ⟨huv, Or.inl ⟨hadj, hdiff⟩⟩
        simp only [hpd, huv, hadj, not_false_eq_true, ↓reduceIte]
        have h1 : 0 ≤ (1 + c) * p v * (1 - p u) + p u * p v := by
          have : 0 ≤ (1 + c) * p v * (1 - p u) :=
            mul_nonneg (mul_nonneg (by linarith) hv0) (by linarith)
          have : 0 ≤ p u * p v := mul_nonneg hu0 hv0
          linarith
        have h2 : 0 ≤ p u * p v := mul_nonneg hu0 hv0
        nlinarith
      · have hnpd : ¬ pairDisagree G P u v := by
          rintro ⟨_, ⟨h, _⟩ | ⟨_, heq⟩⟩
          · exact hadj h
          · exact hdiff heq
        simp only [hnpd, huv, hadj, not_false_eq_true, ↓reduceIte]; linarith
    have h1 := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpt u hu v hv
    refine le_trans ?_ h1
    simp_rw [Finset.sum_sub_distrib]
    have hA : ∑ u ∈ R, ∑ v ∈ O, (if G.Adj u v then (1 + c) * p u else 0) =
        ∑ u ∈ R, (1 + c) * p u * (#(closedNeighborOn G S u ∩ O) : ℝ) := by
      refine Finset.sum_congr rfl fun u huR ↦ ?_
      have hrow : ∑ v ∈ O, (if G.Adj u v then (1 + c) * p u else 0) =
          (1 + c) * p u * ∑ v ∈ O, if v ∈ closedNeighborOn G S u then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hvO ↦ ?_
        have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_RO huR (h ▸ hvO)
        have hmem : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
          rw [mem_closedNeighborOn]; simp [hOS hvO, Ne.symm huv]
        by_cases hadj : G.Adj u v <;> simp [hmem, hadj]
      rw [hrow, Finset.sum_boole]
      have hs : O.filter (· ∈ closedNeighborOn G S u) = closedNeighborOn G S u ∩ O := by
        ext v; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs]
    have hB : ∑ u ∈ R, ∑ v ∈ O, (if G.Adj u v then p v else 0) =
        ∑ v ∈ O, p v * (#(closedNeighborOn G S v ∩ R) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hvO ↦ ?_
      have hrow : ∑ u ∈ R, (if G.Adj u v then p v else 0) =
          p v * ∑ u ∈ R, if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u huR ↦ ?_
        have hvu : v ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_RO huR (h ▸ hvO)
        have hmem : u ∈ closedNeighborOn G S v ↔ G.Adj u v := by
          rw [mem_closedNeighborOn, G.adj_comm]; simp [hRS huR, Ne.symm hvu]
        by_cases hadj : G.Adj u v <;> simp [hmem, hadj]
      rw [hrow, Finset.sum_boole]
      have hs : R.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ R := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs]
    have hC : ∑ u ∈ R, ∑ v ∈ O, p u * p v = ∑ v ∈ O, p v * (∑ u ∈ R, p u) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    rw [hA, hB, hC]
  -- 5. `R × R`.
  have hRR_ge :
      -2 * (∑ u ∈ R, p u * (#((closedNeighborOn G S u ∩ R).erase u) : ℝ)) ≤
      ∑ u ∈ R, ∑ v ∈ R, d u v := by
    rw [← sum_neg_edges_diag G hRS p]
    refine Finset.sum_le_sum fun u huR ↦ Finset.sum_le_sum fun v hvR ↦ ?_
    have huS := hRS huR; have hvS := hRS hvR
    have hu0 := hp_nn u huS; have hv0 := hp_nn v hvS
    have hu1 := hp_le1 u huS; have hv1 := hp_le1 v hvS
    have hsame : P.part u = P.part v := by
      rw [P.part_eq_of_mem hC' (Finset.mem_sdiff.mp huR).1,
        P.part_eq_of_mem hC' (Finset.mem_sdiff.mp hvR).1]
    dsimp [d, l, a]
    by_cases huv : u = v
    · subst huv; simp [not_pairDisagree_self]
    · by_cases hadj : G.Adj u v
      · have hnpd : ¬ pairDisagree G P u v := by
          rintro ⟨_, ⟨_, hne⟩ | ⟨hna, _⟩⟩
          · exact hne hsame
          · exact hna hadj
        simp only [hnpd, huv, hadj, ↓reduceIte, not_false_eq_true, and_self]
        nlinarith
      · have hpd : pairDisagree G P u v := ⟨huv, Or.inr ⟨hadj, hsame⟩⟩
        simp only [hpd, huv, hadj, not_false_eq_true, ↓reduceIte, and_false]
        have hc0 : 0 ≤ c * (p u + p v - p u * p v) := mul_nonneg hc_nn (by nlinarith)
        nlinarith
  -- 6. `O × O`.
  have hOO_ge :
      -2 * (∑ v ∈ O, p v * (#((closedNeighborOn G S v ∩ O).erase v) : ℝ)) -
        (∑ v ∈ O, p v * (∑ w ∈ O, p w)) ≤
      ∑ u ∈ O, ∑ v ∈ O, d u v := by
    rw [← sum_neg_edges_diag G hOS p]
    have hB : ∑ v ∈ O, p v * (∑ w ∈ O, p w) = ∑ u ∈ O, ∑ v ∈ O, p u * p v :=
      Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    rw [hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u huO ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hvO ↦ ?_
    have huS := hOS huO; have hvS := hOS hvO
    have hu0 := hp_nn u huS; have hv0 := hp_nn v hvS
    have hu1 := hp_le1 u huS; have hv1 := hp_le1 v hvS
    have hl_nn : 0 ≤ l u v := by
      dsimp [l]; split_ifs
      · nlinarith
      · rfl
    dsimp [d, a]
    by_cases huv : u = v
    · subst huv; simp; nlinarith
    · by_cases hadj : G.Adj u v <;> simp only [huv, hadj, ↓reduceIte, not_false_eq_true,
        and_self, and_false] <;> nlinarith
  -- Combine with `atom_charging_O_nonneg` and `atom_charging_R_nonneg`!
  have hO := atom_charging_O_nonneg G hK'S hK'ne hC'S hK'C' hε'0 hc_ge_ε' hcross
  have hR := atom_charging_R_nonneg G hK'S hK'ne hC'S hK'C' hε'0 hε' hstop hcross hC'sdiff
  linarith

/-- **Theorem 4 (`thm:pivot-with-good-cluster`, L196 / L764)** on the full graph `G`. -/
theorem pivot_with_good_cluster (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : Finset V} (hKne : K.Nonempty) {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6)
    (hgood : IsGoodCluster G ε' K) :
    expectedAtomAlgCostOn G Finset.univ ε' K ≤
      (2 + 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2)) *
        expectedAtomOptDecrOn G Finset.univ ε' K ∧
    (∀ C ∈ (atomRoundPMF G ε' K).support,
      C.Nonempty ∧ atomStepWorkOn G Finset.univ ε' K ≤ ∑ v ∈ C, closedDegree G v) := by
  have h := pivot_with_good_cluster_on G (Finset.subset_univ K) hKne hε'0 hε'
    ((isGoodCluster_iff G ε' K).mp hgood)
  refine ⟨h.1, fun C hC ↦ ?_⟩
  rw [atomRoundPMF_eq] at hC
  obtain ⟨h1, _, h3⟩ := h.2 C hC
  refine ⟨h1, ?_⟩
  have hdeg : ∑ v ∈ C, closedDegreeOn G Finset.univ v = ∑ v ∈ C, closedDegree G v :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [closedDegreeOn_eq_card, closedDegree_eq_card]
      congr 1; ext w
      simp [mem_closedNeighborOn, mem_closedNeighborFinset]
  exact hdeg ▸ h3

end RatioInequalitiesAndTheorem4

end Papers.arxiv_2603_12052

end
