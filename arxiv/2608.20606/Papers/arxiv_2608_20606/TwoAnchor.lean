module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.TransverseSchur
public import Papers.arxiv_2608_20606.OneAnchor
public import Papers.arxiv_2608_20606.CoefficientTransport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Anchor Negative Type Inequality and Complete-Split Sharpness

Formalization of Section 6's two-anchor theorem (`thm:two-anchor`, `\eqref{eq:kappa-condition}`,
`\eqref{eq:gap-decomposition}`, `\eqref{eq:two-anchor-stability}`), complete-split corollary
(`cor:split-two`), and the `r = 2, 3, 4` exponent table from Eren Ercan, "Ptolemaic negative
type and the values q(6) and q(7)" (`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `hq_le_two_div_of_kappaQ_le`, `kappaQ_le_inv_iff`, `kappaQ_logb_split`: threshold equivalences.
- `twoAnchor_gap_eq`, `twoAnchor_gap_eq_of_dist_pos`, `twoAnchor_gap_stability_eq`,
  `twoAnchor_schur_margin_nonneg`, `twoAnchor_gap_stability`: gap and stability identities.
- `twoAnchor_normalized`, `twoAnchor_normalized_of_mul_le`, `twoAnchor_ineq`,
  `twoAnchor_ineq_of_pos_le`, `twoAnchor_hasSignPatternNegType`,
  `twoAnchor_hasSignPatternNegType_of_le`, `twoAnchor_hasCardSignPatternNegType`: two-anchor
  inequalities (`thm:two-anchor`).
- `one_le_logb_split_iff`, `logb_split_le_log2_three`, `logb_split_mem_Icc_iff`,
  `logb_split_pos`, `twoAnchor_split_ineq`, `twoAnchor_split_constant`,
  `completeSplitWeights_two_pos_card`, `completeSplitWeights_two_neg_card`,
  `twoAnchor_split_weights_eq`, `twoAnchor_split_weights_ineq_iff`,
  `twoAnchor_split_weights_nonpos_iff`, `twoAnchor_split_sharp`, `twoAnchor_split_sharp_pos`,
  `twoAnchor_split_sharp_eq`, `twoAnchor_split_exp_two`, `twoAnchor_split_exp_three`,
  `twoAnchor_split_exp_four`, `twoAnchor_split_table`: sharp complete-split results
  (`cor:split-two`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Exponent threshold equivalences (`\eqref{eq:kappa-condition}`) -/

/-- For `r ≥ 2`, `κ_q ≤ 1 / (r - 1)` implies `h_q ≤ 2 / (r - 1)`. -/
theorem hq_le_two_div_of_kappaQ_le {q : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) : hq q ≤ 2 / ((r : ℝ) - 1) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have h1 : ((r : ℝ) - 1) * kappaQ q ≤ 1 := (le_div_iff₀' hr1).mp hcond
  have h2 : 2 * hq q = 3 * kappaQ q - 1 := by rw [kappaQ_eq_hq]; ring
  exact (le_div_iff₀' hr1).mpr (by nlinarith : ((r : ℝ) - 1) * hq q ≤ 2)

/-- For `r ≥ 2`, `κ_q ≤ 1 / (r - 1)` holds iff `q ≤ log_2(3r / (2(r - 1)))`
(`\eqref{eq:kappa-condition}`). -/
theorem kappaQ_le_inv_iff {q : ℝ} {r : ℕ} (hr : 2 ≤ r) :
    kappaQ q ≤ 1 / ((r : ℝ) - 1) ↔
      q ≤ Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  have h2q : (2 : ℝ) ^ (q + 1) = 2 * (2 : ℝ) ^ q := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  rw [kappaQ_def, h2q]
  constructor
  · intro h
    have h1 := (le_div_iff₀' hr1).mp h
    have h2 : (2 : ℝ) ^ q ≤ 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [← Real.rpow_logb zero_lt_two (by norm_num) hA] at h2
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h2
  · intro h
    have h2 : (2 : ℝ) ^ q ≤ 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) h).trans_eq
        (Real.rpow_logb zero_lt_two (by norm_num) hA)
    have h3 := (le_div_iff₀ (by positivity)).mp h2
    exact (le_div_iff₀' hr1).mpr (by linarith)

/-- Value of `κ_q` at the complete-split threshold `q = log_2(3r / (2(r - 1)))`. -/
theorem kappaQ_logb_split {r : ℕ} (hr : 2 ≤ r) :
    kappaQ (Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1)))) = 1 / ((r : ℝ) - 1) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  rw [kappaQ_def, Real.rpow_add zero_lt_two, Real.rpow_one,
    Real.rpow_logb zero_lt_two (by norm_num) hA]
  field_simp [hr1.ne']; ring

/-! ### Exact two-anchor gap decomposition and copositive stability -/

/-- Exact gap decomposition (`\eqref{eq:gap-decomposition}`) in any pseudo-metric space with
`0 < dist A B`. -/
theorem twoAnchor_gap_eq_of_dist_pos {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    {r : ℕ} {A B : X} (hAB : 0 < dist A B) (y : Fin r → X) (b : ℝ) {c : Fin r → ℝ}
    (hc : ∑ j, c j = 1) :
    -(1 / 2 : ℝ) * Metric.negTypeForm dist q (Sum.elim ![A, B] y)
        (Sum.elim ![1 - b, b] (-c)) =
      (∑ j, ∑ k, c j * c k * schurEntry dist q A B (y j) (y k)) +
        (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 /
          dist A B ^ q := by
  let D : ℝ := dist A B ^ q
  let g : Fin r → ℝ := fun j ↦ schoenbergEntry dist q A B (y j)
  have hDq : D ≠ 0 := (Real.rpow_pos_of_pos hAB q).ne'
  have hbip := Metric.negTypeForm_bipartite_gap (d := (dist : X → X → ℝ))
    dist_comm q ![A, B] y ![1 - b, b] c
  have hcross : (∑ i : Fin 2, ∑ j : Fin r, ![1 - b, b] i * c j * dist (![A, B] i) (y j) ^ q) =
      (1 - b) * ∑ j, c j * dist A (y j) ^ q + b * ∑ j, c j * dist B (y j) ^ q := by
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have haa : (∑ i : Fin 2, ∑ i' : Fin 2,
      ![1 - b, b] i * ![1 - b, b] i' * dist (![A, B] i) (![A, B] i') ^ q) =
      2 * (1 - b) * b * D := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dist_self,
      Real.zero_rpow hq0, mul_zero, zero_add, add_zero, dist_comm B A, D]; ring
  have hR1 : (∑ j, ∑ k, c j * c k * dist A (y j) ^ q) = ∑ j, c j * dist A (y j) ^ q := by
    simp_rw [show ∀ j k, c j * c k * dist A (y j) ^ q = c j * dist A (y j) ^ q * c k
      from fun _ _ ↦ by ring, ← Finset.mul_sum, hc, mul_one]
  have hR2 : (∑ j, ∑ k, c j * c k * dist A (y k) ^ q) = ∑ k, c k * dist A (y k) ^ q := by
    simp_rw [show ∀ j k, c j * c k * dist A (y k) ^ q = c j * (c k * dist A (y k) ^ q)
      from fun _ _ ↦ by ring, ← Finset.mul_sum, ← Finset.sum_mul, hc, one_mul]
  have hgg : (∑ j, ∑ k, (g j * c j) * (g k * c k) / D) = (∑ j, g j * c j) ^ 2 / D := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hschur_entry (j k : Fin r) : c j * c k * schurEntry dist q A B (y j) (y k) =
      (1 / 2 : ℝ) * (c j * c k * dist A (y j) ^ q) +
        (1 / 2 : ℝ) * (c j * c k * dist A (y k) ^ q) -
        (1 / 2 : ℝ) * (c j * c k * dist (y j) (y k) ^ q) - (g j * c j) * (g k * c k) / D := by
    rw [schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_def,
      schoenbergEntry_symm q A (y j) B]
    change c j * c k * ((dist A (y j) ^ q + dist A (y k) ^ q - dist (y j) (y k) ^ q) / 2 -
        g j * g k / D) = _; ring
  have hschur_sum : (∑ j, ∑ k, c j * c k * schurEntry dist q A B (y j) (y k)) =
      (∑ j, c j * dist A (y j) ^ q) - (1 / 2 : ℝ) * (∑ j, ∑ k, c j * c k * dist (y j) (y k) ^ q) -
        (∑ j, g j * c j) ^ 2 / D := by
    simp_rw [hschur_entry, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hR1, hR2, hgg]; ring
  have hg_sum :
      2 * ∑ j, g j * c j = D + ∑ j, c j * dist A (y j) ^ q - ∑ j, c j * dist B (y j) ^ q := by
    have hterm (j : Fin r) :
        2 * (g j * c j) = c j * D + c j * dist A (y j) ^ q - c j * dist B (y j) ^ q := by
      dsimp [g, D]; rw [schoenbergEntry_def]; ring
    rw [Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hc, one_mul]
  have hsq_id : (b * D - ∑ j, g j * c j) ^ 2 / D - (∑ j, g j * c j) ^ 2 / D =
      b ^ 2 * D - b * (D + ∑ j, c j * dist A (y j) ^ q - ∑ j, c j * dist B (y j) ^ q) := by
    rw [← hg_sum]; field_simp [hDq]; ring
  rw [show -(1 / 2 : ℝ) * Metric.negTypeForm dist q (Sum.elim ![A, B] y)
      (Sum.elim ![1 - b, b] (-c)) = (1 / 2 : ℝ) * (-Metric.negTypeForm dist q
      (Sum.elim ![A, B] y) (Sum.elim ![1 - b, b] (-c))) by ring, hbip, hcross, haa, hschur_sum]
  change (1 - b) * ∑ j, c j * dist A (y j) ^ q + b * ∑ j, c j * dist B (y j) ^ q -
      (1 / 2 : ℝ) * (2 * (1 - b) * b * D) -
      (1 / 2 : ℝ) * ∑ j, ∑ k, c j * c k * dist (y j) (y k) ^ q =
    (∑ j, c j * dist A (y j) ^ q - (1 / 2 : ℝ) * ∑ j, ∑ k, c j * c k * dist (y j) (y k) ^ q -
      (∑ j, g j * c j) ^ 2 / D) + (b * D - ∑ j, g j * c j) ^ 2 / D
  linarith [hsq_id]

/-- Exact gap decomposition (`\eqref{eq:gap-decomposition}`) in a metric space with `A ≠ B`. -/
theorem twoAnchor_gap_eq {X : Type*} [MetricSpace X] {q : ℝ} (hq0 : q ≠ 0) {r : ℕ} {A B : X}
    (hAB : A ≠ B) (y : Fin r → X) (b : ℝ) {c : Fin r → ℝ} (hc : ∑ j, c j = 1) :
    -(1 / 2 : ℝ) * Metric.negTypeForm dist q (Sum.elim ![A, B] y)
        (Sum.elim ![1 - b, b] (-c)) =
      (∑ j, ∑ k, c j * c k * schurEntry dist q A B (y j) (y k)) +
        (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 /
          dist A B ^ q :=
  twoAnchor_gap_eq_of_dist_pos hq0 (dist_pos.mpr hAB) y b hc

/-- Four-term copositive stability identity (`\eqref{eq:two-anchor-stability}`) for `0 < q ≤ 2`
and `0 < dist A B`. -/
theorem twoAnchor_gap_stability_eq {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : 0 < q)
    (hq2 : q ≤ 2) {r : ℕ} {A B : X} (hAB : 0 < dist A B) (y : Fin r → X) (b : ℝ)
    {c : Fin r → ℝ} (hc : ∑ j, c j = 1) :
    -(1 / 2 : ℝ) * Metric.negTypeForm dist q (Sum.elim ![A, B] y)
        (Sum.elim ![1 - b, b] (-c)) =
      (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 / dist A B ^ q +
        (1 - ((r : ℝ) - 1) * kappaQ q) *
          ∑ j, (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2 +
        kappaQ q * ∑ j, ∑ k ∈ Finset.Ioi j,
          (c j * Real.sqrt (schurEntry dist q A B (y j) (y j)) -
            c k * Real.sqrt (schurEntry dist q A B (y k) (y k))) ^ 2 +
        2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k *
          (schurEntry dist q A B (y j) (y k) +
            kappaQ q * Real.sqrt (schurEntry dist q A B (y j) (y j) *
              schurEntry dist q A B (y k) (y k))) := by
  rw [twoAnchor_gap_eq_of_dist_pos hq0.ne' hAB y b hc,
    copositive_schur_identity_ordered (fun j k : Fin r ↦ schurEntry dist q A B (y j) (y k))
      (fun j k ↦ schurEntry_symm q A B (y j) (y k)) (kappaQ q) c
      (fun j ↦ schurEntry_diag_nonneg hq0 hq2 A B (y j))]
  ring

/-- Nonnegativity of the transverse Schur margin `ε_{UV} = S_{UV} + κ_q √(S_{UU} S_{VV})`. -/
theorem twoAnchor_schur_margin_nonneg {X : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {A B : X} (hAB : 0 < dist A B)
    (U V : X) :
    0 ≤ schurEntry dist q A B U V +
      kappaQ q * Real.sqrt (schurEntry dist q A B U U * schurEntry dist q A B V V) := by
  linarith [transverse_schur_bound hAB hq1 hq3 U V]

/-- Two-anchor copositive stability decomposition (`\eqref{eq:two-anchor-stability}`) in any
Ptolemaic metric space with `A ≠ B` and `1 ≤ q ≤ log_2 3`. -/
theorem twoAnchor_gap_stability {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ} {A B : X} (hAB : A ≠ B) (y : Fin r → X)
    (b : ℝ) {c : Fin r → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1) :
    -(1 / 2 : ℝ) * Metric.negTypeForm dist q (Sum.elim ![A, B] y)
          (Sum.elim ![1 - b, b] (-c)) =
        (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 / dist A B ^ q +
          (1 - ((r : ℝ) - 1) * kappaQ q) *
            ∑ j, (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2 +
          kappaQ q * ∑ j, ∑ k ∈ Finset.Ioi j,
            (c j * Real.sqrt (schurEntry dist q A B (y j) (y j)) -
              c k * Real.sqrt (schurEntry dist q A B (y k) (y k))) ^ 2 +
          2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k *
            (schurEntry dist q A B (y j) (y k) +
              kappaQ q * Real.sqrt (schurEntry dist q A B (y j) (y j) *
                schurEntry dist q A B (y k) (y k))) ∧
      (∀ j k : Fin r, 0 ≤ schurEntry dist q A B (y j) (y k) +
        kappaQ q * Real.sqrt (schurEntry dist q A B (y j) (y j) *
          schurEntry dist q A B (y k) (y k))) ∧
      0 ≤ 2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k *
        (schurEntry dist q A B (y j) (y k) +
          kappaQ q * Real.sqrt (schurEntry dist q A B (y j) (y j) *
            schurEntry dist q A B (y k) (y k))) := by
  have hAB_pos : 0 < dist A B := dist_pos.mpr hAB
  have heps (j k : Fin r) := twoAnchor_schur_margin_nonneg hq1 hq3 hAB_pos (y j) (y k)
  exact ⟨twoAnchor_gap_stability_eq (lt_of_lt_of_le zero_lt_one hq1)
      (lt_of_le_of_lt hq3 log2_three_lt_two).le hAB_pos y b hc_sum, heps,
    mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hc_nonneg j) (hc_nonneg k)) (heps j k))⟩

/-! ### Normalized and general two-anchor theorem (`thm:two-anchor`) -/

private lemma negTypeForm_twoAnchor_dist_eq_zero {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : q ≠ 0) {r : ℕ} {A B : X} (hAB : dist A B = 0) (y : Fin r → X) {a b : ℝ}
    (hab : a + b = 1) (c : Fin r → ℝ) :
    Metric.negTypeForm dist q (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) =
      Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ A) y) (Sum.elim (fun _ ↦ 1) (-c)) := by
  have hdist (j : Fin r) : dist B (y j) = dist A (y j) := le_antisymm
    (by linarith [dist_triangle B A (y j), dist_comm A B]) (by linarith [dist_triangle A B (y j)])
  have hbip := Metric.negTypeForm_bipartite_gap (d := (dist : X → X → ℝ))
    dist_comm q ![A, B] y ![a, b] c
  have hone := oneAnchor_gap_eq_sum hq0 A y c
  have hcross : (∑ i : Fin 2, ∑ j : Fin r, ![a, b] i * c j * dist (![A, B] i) (y j) ^ q) =
      ∑ j : Fin r, c j * dist A (y j) ^ q := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdist, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      calc a * c j * dist A (y j) ^ q + b * c j * dist A (y j) ^ q
          = (a + b) * (c j * dist A (y j) ^ q) := by ring
        _ = c j * dist A (y j) ^ q := by rw [hab, one_mul]
  have haa : (∑ i : Fin 2, ∑ i' : Fin 2,
      ![a, b] i * ![a, b] i' * dist (![A, B] i) (![A, B] i') ^ q) = 0 := by
    simp [Fin.sum_univ_two, dist_comm B A, hAB, Real.zero_rpow hq0]
  linarith

/-- Normalized two-anchor inequality (`thm:two-anchor`) under `((r : ℝ) - 1) * κ_q ≤ 1`,
handling both `dist A B = 0` and `0 < dist A B`, as well as `r = 1`. -/
theorem twoAnchor_normalized_of_mul_le {X : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ}
    (hcond : ((r : ℝ) - 1) * kappaQ q ≤ 1) (A B : X) (y : Fin r → X) {a b : ℝ}
    (hab : a + b = 1) {c : Fin r → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1) :
    Metric.negTypeForm dist q (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) ≤ 0 := by
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ≤ 2 := (lt_of_le_of_lt hq3 log2_three_lt_two).le
  by_cases hAB : dist A B = 0
  · rw [negTypeForm_twoAnchor_dist_eq_zero hq0 hAB y hab c]
    rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
    · have h0 : r = 0 := by omega
      subst h0; simp at hc_sum
    · have hgap := oneAnchor_gap_eq_sum hq0 A y c
      have hc0 : c 0 = 1 := by simpa using hc_sum
      have hnn : 0 ≤ dist A (y 0) ^ q := Real.rpow_nonneg dist_nonneg q
      simp only [Fin.sum_univ_one, hc0, one_mul, dist_self, Real.zero_rpow hq0, mul_zero,
        sub_zero] at hgap; linarith
    · have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hkappa : kappaQ q ≤ 1 / ((r : ℝ) - 1) := (le_div_iff₀' (by linarith)).mpr hcond
      exact oneAnchor_normalized hq1 hq2 hr2 (hq_le_two_div_of_kappaQ_le hr2 hkappa) A y
        hc_nonneg hc_sum
  · have hAB_pos : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm hAB)
    rw [show a = 1 - b by linarith]
    have heq := twoAnchor_gap_stability_eq (lt_of_lt_of_le zero_lt_one hq1) hq2 hAB_pos y b hc_sum
    have hD_nn : 0 ≤ (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 /
        dist A B ^ q := div_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg q)
    have h1_nn : 0 ≤ (1 - ((r : ℝ) - 1) * kappaQ q) *
        ∑ j, (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hcond) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2_nn : 0 ≤ kappaQ q * ∑ j, ∑ k ∈ Finset.Ioi j,
        (c j * Real.sqrt (schurEntry dist q A B (y j) (y j)) -
          c k * Real.sqrt (schurEntry dist q A B (y k) (y k))) ^ 2 :=
      mul_nonneg (kappaQ_nonneg hq1)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3_nn : 0 ≤ 2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k *
        (schurEntry dist q A B (y j) (y k) +
          kappaQ q * Real.sqrt (schurEntry dist q A B (y j) (y j) *
            schurEntry dist q A B (y k) (y k))) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hc_nonneg j) (hc_nonneg k))
          (twoAnchor_schur_margin_nonneg hq1 hq3 hAB_pos (y j) (y k)))
    linarith

/-- Normalized two-anchor inequality (`thm:two-anchor`) for `r ≥ 2` under `κ_q ≤ 1 / (r - 1)`. -/
theorem twoAnchor_normalized {X : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ} (hr : 2 ≤ r)
    (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) (A B : X) (y : Fin r → X) {a b : ℝ}
    (hab : a + b = 1) {c : Fin r → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1) :
    Metric.negTypeForm dist q (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) ≤ 0 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact twoAnchor_normalized_of_mul_le hq1 hq3 ((le_div_iff₀' (by linarith)).mp hcond) A B y hab
    hc_nonneg hc_sum

private lemma negTypeForm_two_pos_eq {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] (q : ℝ)
    (x : ι → X) {z : ι → ℝ} (hz_sum : ∑ i, z i = 0) (hpos : posCount z = 2) :
    ∃ (r' : ℕ) (_ : 1 ≤ r') (_ : r' = negCount z) (M : ℝ) (_ : 0 < M) (A B : X)
      (y : Fin r' → X) (a b : ℝ) (c : Fin r' → ℝ),
      a + b = 1 ∧ (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧
        Metric.negTypeForm dist q x z =
          M ^ 2 * Metric.negTypeForm dist q (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) := by
  classical
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < z i
  let N : Finset ι := Finset.univ.filter fun i ↦ z i < 0
  have hP_card : P.card = 2 := by simpa [P, posCount_def] using hpos
  obtain ⟨i₁, i₂, hi₁₂, hP_eq⟩ := Finset.card_eq_two.mp hP_card
  have hi₁_pos : 0 < z i₁ := (Finset.mem_filter.mp (hP_eq ▸ by simp : i₁ ∈ P)).2
  have hi₂_pos : 0 < z i₂ := (Finset.mem_filter.mp (hP_eq ▸ by simp : i₂ ∈ P)).2
  have hi₁_not_N : i₁ ∉ N := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
  have hi₂_not_N : i₂ ∉ N := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
  have hzero_outside : ∀ i ∉ insert i₁ (insert i₂ N), z i = 0 := by
    intro i hi; simp only [Finset.mem_insert, not_or] at hi
    have hle : z i ≤ 0 := by
      by_contra hlt; push Not at hlt
      have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> [exact hi.1 rfl; exact hi.2.1 rfl]
    have hge : 0 ≤ z i := by
      by_contra hneg; push Not at hneg
      exact hi.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩)
    linarith
  let eN : Fin N.card ≃ {i : ι // i ∈ N} :=
    ((Fintype.equivFin {i : ι // i ∈ N}).trans (finCongr (Fintype.card_coe N))).symm
  let yIdx : Fin N.card → ι := fun j ↦ (eN j).1
  let M : ℝ := z i₁ + z i₂
  have hM_pos : 0 < M := add_pos hi₁_pos hi₂_pos
  let a : ℝ := z i₁ / M; let b : ℝ := z i₂ / M
  let c : Fin N.card → ℝ := fun j ↦ -(z (yIdx j)) / M
  have hab : a + b = 1 := by dsimp [a, b, M]; field_simp [hM_pos.ne']
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦
    div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp (eN j).2).2.le) hM_pos.le
  let idx : Fin 2 ⊕ Fin N.card → ι := Sum.elim ![i₁, i₂] yIdx
  let pts : Fin 2 ⊕ Fin N.card → X := Sum.elim ![x i₁, x i₂] (x ∘ yIdx)
  let w : Fin 2 ⊕ Fin N.card → ℝ := Sum.elim ![a, b] (-c)
  have helim (v : Fin 2 ⊕ Fin N.card) : x (idx v) = pts v := by
    cases v with | inl k => fin_cases k <;> rfl | inr j => rfl
  have hsum_z (g : ι → ℝ) : ∑ i : ι, z i * g i = M * ∑ u, w u * g (idx u) := by
    have hsub : ∑ i : ι, z i * g i = ∑ i ∈ insert i₁ (insert i₂ N), z i * g i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [hzero_outside i hi, zero_mul]).symm
    have hNsum : ∑ i ∈ N, z i * g i = ∑ j : Fin N.card, z (yIdx j) * g (yIdx j) := by
      rw [← Finset.sum_coe_sort N (fun i ↦ z i * g i)]
      exact (Fintype.sum_equiv eN (fun j ↦ z (yIdx j) * g (yIdx j))
        (fun i ↦ z i.1 * g i.1) fun _ ↦ rfl).symm
    rw [hsub, Finset.sum_insert (by simp [Finset.mem_insert, hi₁₂, hi₁_not_N]),
      Finset.sum_insert hi₂_not_N, hNsum, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [w, idx, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.neg_apply, mul_add, Finset.mul_sum]
    have ha_eq : z i₁ * g i₁ = M * (a * g i₁) := by dsimp [a]; field_simp [hM_pos.ne']
    have hb_eq : z i₂ * g i₂ = M * (b * g i₂) := by dsimp [b]; field_simp [hM_pos.ne']
    have hterm : (∑ j : Fin N.card, z (yIdx j) * g (yIdx j)) =
        ∑ j : Fin N.card, M * (-c j * g (yIdx j)) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; field_simp [hM_pos.ne']
    rw [ha_eq, hb_eq, hterm]; ring
  have hc_sum : ∑ j : Fin N.card, c j = 1 := by
    have h1 := hsum_z (fun _ ↦ (1 : ℝ))
    simp only [w, mul_one, hz_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply,
      Finset.sum_neg_distrib] at h1
    linarith [(mul_eq_zero.mp h1.symm).resolve_left hM_pos.ne']
  have hr'_pos : 1 ≤ N.card := by
    by_contra hlt; have h0 : N.card = 0 := by omega
    have hzero : ∑ j : Fin N.card, c j = 0 := Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h0 ▸ j)
    linarith
  have hform : Metric.negTypeForm dist q x z = M ^ 2 * Metric.negTypeForm dist q pts w := by
    simp only [Metric.negTypeForm_def]
    simp_rw [show ∀ i j, z i * z j * dist (x i) (x j) ^ q = z i * (z j * dist (x i) (x j) ^ q)
      from fun _ _ ↦ by ring, ← Finset.mul_sum]
    have hinner (i : ι) :
        ∑ j : ι, z j * dist (x i) (x j) ^ q = M * ∑ v, w v * dist (x i) (pts v) ^ q := by
      rw [hsum_z (fun j ↦ dist (x i) (x j) ^ q)]
      exact congrArg (M * ·) (Finset.sum_congr rfl fun v _ ↦ by rw [helim v])
    simp_rw [hinner, show ∀ i, z i * (M * ∑ v, w v * dist (x i) (pts v) ^ q) =
        M * (z i * ∑ v, w v * dist (x i) (pts v) ^ q) from fun _ ↦ by ring, ← Finset.mul_sum,
      hsum_z (fun i ↦ ∑ v, w v * dist (x i) (pts v) ^ q), ← mul_assoc, ← sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [helim u]; ring
  exact ⟨N.card, hr'_pos, by simp [N, negCount_def], M, hM_pos, x i₁, x i₂, x ∘ yIdx, a, b, c,
    hab, hc_nonneg, hc_sum, hform⟩

/-- General zero-sum two-anchor inequality (`thm:two-anchor`): for any Ptolemaic pseudo-metric
space, `1 ≤ q ≤ log_2 3`, `r ≥ 2`, and `κ_q ≤ 1 / (r - 1)`, every zero-sum vector with
`posCount z = 2` and `negCount z ≤ r` has nonpositive `Metric.negTypeForm`. -/
theorem twoAnchor_ineq {X ι : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X] [Fintype ι]
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ} (hr : 2 ≤ r)
    (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) (x : ι → X) {z : ι → ℝ} (hz_sum : ∑ i, z i = 0)
    (hpos : posCount z = 2) (hneg : negCount z ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  obtain ⟨r', _, hr'_eq, M, _, A, B, y, a, b, c, hab, hc_nonneg, hc_sum, hform⟩ :=
    negTypeForm_two_pos_eq q x hz_sum hpos
  have hr'r : (r' : ℝ) ≤ r := by exact_mod_cast (hr'_eq ▸ hneg)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hmul_r : ((r : ℝ) - 1) * kappaQ q ≤ 1 := (le_div_iff₀' (by linarith)).mp hcond
  have hmul_r' : ((r' : ℝ) - 1) * kappaQ q ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) (kappaQ_nonneg hq1)).trans hmul_r
  rw [hform]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M)
    (twoAnchor_normalized_of_mul_le hq1 hq3 hmul_r' A B y hab hc_nonneg hc_sum)

/-- Generalization of `twoAnchor_ineq` allowing at most two positive coefficients. -/
theorem twoAnchor_ineq_of_pos_le {X ι : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    [Fintype ι] {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ} (hr : 2 ≤ r)
    (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) (x : ι → X) {z : ι → ℝ} (hz_sum : ∑ i, z i = 0)
    (hpos : posCount z ≤ 2) (hneg : negCount z ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  rcases Nat.le_succ_iff.mp hpos with hle1 | h2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [eq_zero_of_posCount_eq_zero hz_sum h0, Metric.negTypeForm_zero]
    · classical
      exact oneAnchor_ineq hq1 (lt_of_le_of_lt hq3 log2_three_lt_two).le hr
        (hq_le_two_div_of_kappaQ_le hr hcond) x hz_sum
        (by simpa [posCount_def] using h1) (by simpa [negCount_def] using hneg)
  · exact twoAnchor_ineq hq1 hq3 hr hcond x hz_sum h2 hneg

/-- Sign-pattern `2 + b` negative type for Ptolemaic spaces whenever `b ≤ r`, `2 ≤ r`,
`1 ≤ q ≤ log_2 3`, and `κ_q ≤ 1 / (r - 1)`. -/
theorem twoAnchor_hasSignPatternNegType_of_le {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    {b r : ℕ} (hbr : b ≤ r) (hr : 2 ≤ r) (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) :
    HasSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) q 2 b := by
  rw [hasSignPatternNegType_def]
  intro X _ _ _ c hc ha hb
  rw [Metric.negTypeFormSelf_eq_negTypeForm]
  exact twoAnchor_ineq hq1 hq3 hr hcond id hc ha (hb.le.trans hbr)

/-- Sign-pattern `2 + r` negative type for Ptolemaic spaces (`thm:two-anchor`). -/
theorem twoAnchor_hasSignPatternNegType {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    {r : ℕ} (hr : 2 ≤ r) (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) :
    HasSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) q 2 r :=
  twoAnchor_hasSignPatternNegType_of_le hq1 hq3 le_rfl hr hcond

/-- Fixed-cardinality sign-pattern `2 + r` negative type for Ptolemaic spaces. -/
theorem twoAnchor_hasCardSignPatternNegType (m : ℕ) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) {r : ℕ} (hr : 2 ≤ r) (hcond : kappaQ q ≤ 1 / ((r : ℝ) - 1)) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) m q 2 r :=
  (hasSignPatternNegType_iff_forall_card _ q 2 r).mp
    (twoAnchor_hasSignPatternNegType hq1 hq3 hr hcond) m

/-! ### Complete-split sharpness (`cor:split-two`) and `r = 2, 3, 4` table -/

/-- For `r ≥ 2`, `1 ≤ log_2(3r / (2(r - 1)))` iff `r ≤ 4`. -/
theorem one_le_logb_split_iff {r : ℕ} (hr : 2 ≤ r) :
    1 ≤ Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) ↔ r ≤ 4 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  constructor
  · intro h
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
    rw [Real.rpow_one, Real.rpow_logb zero_lt_two (by norm_num) hA, le_div_iff₀ (by positivity)]
      at hpow
    exact_mod_cast (by linarith : (r : ℝ) ≤ 4)
  · intro h
    have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast h
    have hle : (2 : ℝ) ≤ 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    conv_lhs => rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two zero_lt_two hA).mpr hle

/-- For `r ≥ 2`, `log_2(3r / (2(r - 1))) ≤ log_2 3`. -/
theorem logb_split_le_log2_three {r : ℕ} (hr : 2 ≤ r) :
    Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) ≤ Real.logb 2 3 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  exact (Real.logb_le_logb one_lt_two hA (by norm_num)).mpr
    ((div_le_iff₀ (by positivity)).mpr (by linarith))

/-- For `r ≥ 2`, `q_{2,r} ∈ [1, log_2 3]` iff `r ≤ 4`. -/
theorem logb_split_mem_Icc_iff {r : ℕ} (hr : 2 ≤ r) :
    Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) ∈ Set.Icc 1 (Real.logb 2 3) ↔ r ≤ 4 :=
  ⟨fun h ↦ (one_le_logb_split_iff hr).mp h.1,
    fun h ↦ ⟨(one_le_logb_split_iff hr).mpr h, logb_split_le_log2_three hr⟩⟩

/-- For `r ≥ 2`, `0 < log_2(3r / (2(r - 1)))`. -/
theorem logb_split_pos {r : ℕ} (hr : 2 ≤ r) :
    0 < Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  exact Real.logb_pos one_lt_two (by rw [one_lt_div (by positivity)]; linarith)

/-- Complete-split two-anchor inequality (`cor:split-two`) in vector form for
`1 ≤ q ≤ q_{2,r}`. -/
theorem twoAnchor_split_ineq {X ι : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    [Fintype ι] {r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq1 : 1 ≤ q)
    (hq_le : q ≤ Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1)))) (x : ι → X) {z : ι → ℝ}
    (hz_sum : ∑ i, z i = 0) (hpos : posCount z = 2) (hneg : negCount z ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 :=
  twoAnchor_ineq hq1 (hq_le.trans (logb_split_le_log2_three hr)) hr
    ((kappaQ_le_inv_iff hr).mpr hq_le) x hz_sum hpos hneg

/-- Complete-split two-anchor sign-pattern theorem (`cor:split-two`): whenever `r ≥ 2` and
`1 ≤ q ≤ log_2(3r / (2(r - 1)))`, every Ptolemaic space satisfies the `2 + r` negative-type
inequality. -/
theorem twoAnchor_split_constant {r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq1 : 1 ≤ q)
    (hq_le : q ≤ Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1)))) :
    HasSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) q 2 r :=
  twoAnchor_hasSignPatternNegType hq1 (hq_le.trans (logb_split_le_log2_three hr)) hr
    ((kappaQ_le_inv_iff hr).mpr hq_le)

/-- `Metric.completeSplitWeights 2 r` has `2` positive weights. -/
theorem completeSplitWeights_two_pos_card (r : ℕ) :
    posCount (Metric.completeSplitWeights 2 r) = 2 := by
  classical
  let S : Finset (Metric.CompleteSplit 2 r) :=
    Finset.univ.image (fun i : Fin 2 ↦ Metric.CompleteSplit.mk (Sum.inl i))
  have heq : (Finset.univ.filter fun u : Metric.CompleteSplit 2 r ↦
      0 < Metric.completeSplitWeights 2 r u) = S := by
    ext ⟨s | t⟩ <;> simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Metric.CompleteSplit.mk.injEq]
    · simp only [Metric.completeSplitWeights_inl, Nat.cast_ofNat, Sum.inl.injEq]
      exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ by norm_num⟩
    · simp only [Metric.completeSplitWeights_inr, reduceCtorEq, exists_false, iff_false, not_lt]
      linarith [show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity]
  rw [posCount_def, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ r`, `Metric.completeSplitWeights 2 r` has `r` negative weights. -/
theorem completeSplitWeights_two_neg_card {r : ℕ} (hr : 1 ≤ r) :
    negCount (Metric.completeSplitWeights 2 r) = r := by
  classical
  have hrpos : (0 : ℝ) < r := by positivity
  let S : Finset (Metric.CompleteSplit 2 r) :=
    Finset.univ.image (fun j : Fin r ↦ Metric.CompleteSplit.mk (Sum.inr j))
  have heq : (Finset.univ.filter fun u : Metric.CompleteSplit 2 r ↦
      Metric.completeSplitWeights 2 r u < 0) = S := by
    ext ⟨s | t⟩ <;> simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Metric.CompleteSplit.mk.injEq]
    · simp only [Metric.completeSplitWeights_inl, Nat.cast_ofNat, reduceCtorEq, exists_false,
        iff_false, not_lt]; norm_num
    · simp only [Metric.completeSplitWeights_inr, Sum.inr.injEq]
      exact ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ neg_lt_zero.mpr (div_pos zero_lt_one hrpos)⟩
  rw [negCount_def, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- Explicit gap identity on `Metric.CompleteSplit 2 r` with weights `1/2, 1/2` and `-1/r`:
`negTypeFormSelf = 2 * (1 / 4 + (r - 1) / (2r) * 2^q - 1)`. -/
theorem twoAnchor_split_weights_eq {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : q ≠ 0) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 2 r) q (Metric.completeSplitWeights 2 r) =
      2 * (1 / 4 + ((r : ℝ) - 1) / (2 * (r : ℝ)) * (2 : ℝ) ^ q - 1) := by
  rw [Metric.completeSplit_negTypeForm_weights (by omega) hr hq0]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp [hr0]; ring

/-- Equivalence `1 / 4 + ((r - 1) / (2r)) * 2^q ≤ 1 ↔ q ≤ log_2(3r / (2(r - 1)))` from the proof
of `cor:split-two`. -/
theorem twoAnchor_split_weights_ineq_iff {r : ℕ} (hr : 2 ≤ r) (q : ℝ) :
    1 / 4 + ((r : ℝ) - 1) / (2 * (r : ℝ)) * (2 : ℝ) ^ q ≤ 1 ↔
      q ≤ Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  have hid : ((r : ℝ) - 1) / (2 * (r : ℝ)) * (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) = 3 / 4 := by
    field_simp [hr_pos.ne', hr1.ne']; ring
  constructor
  · intro h
    have h'' := mul_le_mul_of_nonneg_left (by linarith :
      ((r : ℝ) - 1) / (2 * (r : ℝ)) * (2 : ℝ) ^ q ≤ 3 / 4) (by positivity : 0 ≤ 2 * (r : ℝ))
    have lhs_eq : 2 * (r : ℝ) * (((r : ℝ) - 1) / (2 * (r : ℝ)) * (2 : ℝ) ^ q) =
        ((r : ℝ) - 1) * (2 : ℝ) ^ q := by field_simp [hr_pos.ne']
    have hpow : (2 : ℝ) ^ q ≤ 3 * (r : ℝ) / (2 * ((r : ℝ) - 1)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [← Real.rpow_logb zero_lt_two (by norm_num) hA] at hpow
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
  · intro h
    have hpow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h).trans_eq
      (Real.rpow_logb zero_lt_two (by norm_num) hA)
    have hmul := mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ ((r : ℝ) - 1) / (2 * (r : ℝ)))
    linarith

/-- Nonpositivity of `Metric.negTypeFormSelf (CompleteSplit 2 r) q (completeSplitWeights 2 r)`
iff `1 / 4 + ((r - 1) / (2r)) * 2^q ≤ 1` for `q ≠ 0` and `1 ≤ r`. -/
theorem twoAnchor_split_weights_nonpos_iff {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : q ≠ 0) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 2 r) q (Metric.completeSplitWeights 2 r) ≤ 0 ↔
      1 / 4 + ((r : ℝ) - 1) / (2 * (r : ℝ)) * (2 : ℝ) ^ q ≤ 1 := by
  rw [twoAnchor_split_weights_eq hr hq0]
  constructor <;> intro h <;> linarith

/-- For `r ≥ 2` and `q > log_2(3r / (2(r - 1)))`, `Metric.completeSplitWeights 2 r` gives a
strictly positive `Metric.negTypeFormSelf` on `Metric.CompleteSplit 2 r`. -/
theorem twoAnchor_split_sharp_pos {r : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) < q) :
    0 < Metric.negTypeFormSelf (Metric.CompleteSplit 2 r) q
      (Metric.completeSplitWeights 2 r) := by
  have hq0 : q ≠ 0 := ((logb_split_pos hr).trans hq).ne'
  by_contra hle; push Not at hle
  linarith [(twoAnchor_split_weights_ineq_iff hr q).mp
    ((twoAnchor_split_weights_nonpos_iff (by omega) hq0).mp hle)]

/-- Sharpness of `cor:split-two` on `Metric.CompleteSplit 2 r`: for `r ≥ 2` and
`q > log_2(3r / (2(r - 1)))`, `Metric.CompleteSplit 2 r` fails to have `q`-negative type. -/
theorem twoAnchor_split_sharp {r : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))) < q) :
    ¬ Metric.HasNegType (Metric.CompleteSplit 2 r) q := by
  have hq' : Real.logb 2 ((((2 : ℕ) : ℝ) + 1) * r / ((2 : ℕ) * (r - 1))) < q := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hq
  exact Metric.not_hasNegType_completeSplit_of_gt (by omega) hr hq'

/-- At the threshold `q = log_2(3r / (2(r - 1)))`, `Metric.completeSplitWeights 2 r` attains
exact equality `0` on `Metric.CompleteSplit 2 r`. -/
theorem twoAnchor_split_sharp_eq {r : ℕ} (hr : 2 ≤ r) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 2 r)
      (Real.logb 2 (3 * (r : ℝ) / (2 * ((r : ℝ) - 1))))
      (Metric.completeSplitWeights 2 r) = 0 := by
  rw [twoAnchor_split_weights_eq (by omega) (logb_split_pos hr).ne']
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)]
  field_simp [hr_pos.ne', hr1.ne']; ring

/-- `r = 2` row of the complete-split table: `2^{q_{2,2}} = 3` and `q_{2,2} = log_2 3`. -/
theorem twoAnchor_split_exp_two :
    Real.logb 2 (3 * ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = Real.logb 2 3 ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = 3 := by
  rw [show 3 * ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1)) = 3 by norm_num,
    Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- `r = 3` row of the complete-split table: `2^{q_{2,3}} = 9 / 4` and `q_{2,3} = q_*`. -/
theorem twoAnchor_split_exp_three :
    Real.logb 2 (3 * ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) = qstar ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) = 9 / 4 := by
  rw [show 3 * ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1)) = 9 / 4 by norm_num,
    Real.rpow_logb zero_lt_two (by norm_num) (by norm_num), ← qstar_def]
  exact ⟨rfl, rfl⟩

/-- `r = 4` row of the complete-split table: `2^{q_{2,4}} = 2` and `q_{2,4} = 1`. -/
theorem twoAnchor_split_exp_four :
    Real.logb 2 (3 * ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) = 1 ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) = 2 := by
  rw [show 3 * ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = 2 by norm_num,
    Real.logb_self_eq_one one_lt_two, Real.rpow_one]
  exact ⟨rfl, rfl⟩

/-- Complete-split table for `r = 2, 3, 4` (`cor:split-two`). -/
theorem twoAnchor_split_table :
    (Real.logb 2 (3 * ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = Real.logb 2 3 ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = 3) ∧
    (Real.logb 2 (3 * ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) = qstar ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) = 9 / 4) ∧
    (Real.logb 2 (3 * ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) = 1 ∧
      (2 : ℝ) ^ Real.logb 2 (3 * ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) = 2) :=
  ⟨twoAnchor_split_exp_two, twoAnchor_split_exp_three, twoAnchor_split_exp_four⟩

end Papers.arxiv_2608_20606
