module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_23035.Parameters

/-!
# Parameter Selection Table and Step-Size Remark for TRIGA

Formalization of the parameter selection table,
its soundness and nonemptiness proofs, the counterexample and repair for the printed Row 5 lower
bound on `b`, and the free-`q` step-size selection from
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* **Table thresholds and row predicates**: `Papers.arxiv_2601_23035.tableAHat`,
  `Papers.arxiv_2601_23035.tableAHat_def`, `Papers.arxiv_2601_23035.tableBHat`,
  `Papers.arxiv_2601_23035.tableBHat_def`, `Papers.arxiv_2601_23035.tableLambdaHat`,
  `Papers.arxiv_2601_23035.tableLambdaHat_def`, `Papers.arxiv_2601_23035.TableRow1`–`TableRow4`,
  `Papers.arxiv_2601_23035.PrintedTableRow5`, `Papers.arxiv_2601_23035.RepairedTableRow5`,
  `Papers.arxiv_2601_23035.TableRow6`, and their `_def` / `_iff` lemmas.
* **Erratum 2 counterexample**: `Papers.arxiv_2601_23035.errata_printedTableRow5_empty`.
* **Soundness and nonemptiness**: `Papers.arxiv_2601_23035.trigaK1_of_tableRow1`–
  `trigaK1_of_tableRow4`, `Papers.arxiv_2601_23035.trigaK1_of_repairedTableRow5`,
  `Papers.arxiv_2601_23035.trigaK1_of_tableRow6`, `Papers.arxiv_2601_23035.exists_tableRow1`–
  `exists_tableRow4`, `Papers.arxiv_2601_23035.exists_repairedTableRow5`,
  `Papers.arxiv_2601_23035.exists_tableRow6`.
* **Step-size and parameter selection**:
  `Papers.arxiv_2601_23035.exists_trigaK1_of_mul_lt_div`,
  `Papers.arxiv_2601_23035.exists_trigaK1_of_mul_lt_one`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
*  (lines 851–866): `tableAHat`, `tableBHat`,
  `tableLambdaHat`, `TableRow1`–`TableRow4`, `PrintedTableRow5`, `RepairedTableRow5`, `TableRow6`,
  `errata_printedTableRow5_empty`, `trigaK1_of_*`, `exists_*`.
*  (lines 868–872): `exists_trigaK1_of_mul_lt_div`,
  `exists_trigaK1_of_mul_lt_one`.

## Formalization Notes

In `AHN_12-01-2026.tex`, Table
`\ref{table:condition_necessary_parameters}` (line 861), Row 5 prints
$b \in ]\widehat{b}, +\infty[$ together with $\lambda \in ]\widehat{\lambda}, \delta[$ for
$\delta \ge 2$, $q \in ]0, 1]$, and $a \in ]1/q, +\infty[$. Since $a > 1/q$ makes
$\kappa := a / (1 + a(1 - q)) > 1$, the lower bound $b > \widehat{b}$ only yields
$\lambda_+ < \kappa \delta$, not $\lambda_+ < \delta$; for $\widehat{b} < b \le \delta^2$ one has
$\widehat{\lambda} \ge \delta$, so $]\widehat{\lambda}, \delta[$ is empty (for example at
$\delta = 3$, $q = 1$, $a = 2$, $b = 2$, where $\widehat{b} = 36/19 < 2$ and
$\widehat{\lambda} = 3 + \sqrt{7} > 3$, formalized in `errata_printedTableRow5_empty`).
Replacing $b > \widehat{b}$ with $b > \delta^2$ restores soundness and nonemptiness
(`RepairedTableRow5`, `trigaK1_of_repairedTableRow5`, `exists_repairedTableRow5`).
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Set
open scoped Topology

/-! ### Table thresholds and row predicates -/

/-- Threshold $\widehat{a}(\delta, q)$ used in Row 4 of the parameter selection table for
$\delta \ge 2$ and $0 < q \le 1$. -/
def tableAHat (δ q : ℝ) : ℝ :=
  max ((q + 1) / (q ^ 2 + q + 1))
    ((1 + Real.sqrt (1 - 4 / δ ^ 2)) / (2 - (1 + Real.sqrt (1 - 4 / δ ^ 2)) * (1 - q)))

/-- Definitional equality unfolding `tableAHat`. -/
theorem tableAHat_def (δ q : ℝ) :
    tableAHat δ q =
      max ((q + 1) / (q ^ 2 + q + 1))
        ((1 + Real.sqrt (1 - 4 / δ ^ 2)) / (2 - (1 + Real.sqrt (1 - 4 / δ ^ 2)) * (1 - q))) := by
  rfl

/-- Threshold $\widehat{b}(\delta, q, a)$ used in the parameter selection table for
$\delta \ge 2$ and $0 < q \le 1$. -/
def tableBHat (δ q a : ℝ) : ℝ :=
  (a * δ) ^ 2 / (δ ^ 2 * a * (a * q - 1) + (1 + a * (1 - q)) ^ 2)

/-- Definitional equality unfolding `tableBHat`. -/
theorem tableBHat_def (δ q a : ℝ) :
    tableBHat δ q a =
      (a * δ) ^ 2 / (δ ^ 2 * a * (a * q - 1) + (1 + a * (1 - q)) ^ 2) := by
  rfl

/-- Lower threshold $\widehat{\lambda}(\delta, q, b)$ used in the large-`δ` regime ($\delta \ge 2$)
of the parameter selection table. -/
def tableLambdaHat (δ q b : ℝ) : ℝ :=
  max ((1 + q) / (2 + q) * δ) (lambdaPlus δ b)

/-- Definitional equality unfolding `tableLambdaHat`. -/
theorem tableLambdaHat_def (δ q b : ℝ) :
    tableLambdaHat δ q b = max ((1 + q) / (2 + q) * δ) (lambdaPlus δ b) := by
  rfl

/-- Parameter region for the first regime of the parameter table:
`0 < δ < 2`, `0 < q ≤ 1`, `(q + 1) / (q^2 + q + 1) < a ≤ 1 / q`, `4 / (4 - δ^2) < b`,
and `(1 + q) / (2 + q) * δ < lam < a / (1 + a * (1 - q)) * δ`. -/
def TableRow1 (δ q a b lam : ℝ) : Prop :=
  0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ (q + 1) / (q ^ 2 + q + 1) < a ∧ a ≤ 1 / q ∧
    4 / (4 - δ ^ 2) < b ∧ (1 + q) / (2 + q) * δ < lam ∧ lam < a / (1 + a * (1 - q)) * δ

/-- Definitional equality unfolding `TableRow1`. -/
theorem tableRow1_def (δ q a b lam : ℝ) :
    TableRow1 δ q a b lam =
      (0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ (q + 1) / (q ^ 2 + q + 1) < a ∧ a ≤ 1 / q ∧
        4 / (4 - δ ^ 2) < b ∧ (1 + q) / (2 + q) * δ < lam ∧ lam < a / (1 + a * (1 - q)) * δ) := by
  rfl

@[simp, grind =]
theorem tableRow1_iff {δ q a b lam : ℝ} :
    TableRow1 δ q a b lam ↔
      0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ (q + 1) / (q ^ 2 + q + 1) < a ∧ a ≤ 1 / q ∧
        4 / (4 - δ ^ 2) < b ∧ (1 + q) / (2 + q) * δ < lam ∧ lam < a / (1 + a * (1 - q)) * δ := by
  exact Iff.rfl

/-- Parameter region for the second regime of the parameter table:
`0 < δ < 2`, `0 < q ≤ 1`, `1 / q < a`, `4 / (4 - δ^2) < b`,
and `(1 + q) / (2 + q) * δ < lam < δ`. -/
def TableRow2 (δ q a b lam : ℝ) : Prop :=
  0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ 4 / (4 - δ ^ 2) < b ∧
    (1 + q) / (2 + q) * δ < lam ∧ lam < δ

/-- Definitional equality unfolding `TableRow2`. -/
theorem tableRow2_def (δ q a b lam : ℝ) :
    TableRow2 δ q a b lam =
      (0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ 4 / (4 - δ ^ 2) < b ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ) := by
  rfl

@[simp, grind =]
theorem tableRow2_iff {δ q a b lam : ℝ} :
    TableRow2 δ q a b lam ↔
      0 < δ ∧ δ < 2 ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ 4 / (4 - δ ^ 2) < b ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ := by
  exact Iff.rfl

/-- Parameter region for the third regime of the parameter table:
`0 < δ < 2`, `1 < q`, `1 / (q - 1) < a`, `4 / (4 - δ^2) < b`,
and `(1 + q) / (2 + q) * δ < lam < δ`. -/
def TableRow3 (δ q a b lam : ℝ) : Prop :=
  0 < δ ∧ δ < 2 ∧ 1 < q ∧ 1 / (q - 1) < a ∧ 4 / (4 - δ ^ 2) < b ∧
    (1 + q) / (2 + q) * δ < lam ∧ lam < δ

/-- Definitional equality unfolding `TableRow3`. -/
theorem tableRow3_def (δ q a b lam : ℝ) :
    TableRow3 δ q a b lam =
      (0 < δ ∧ δ < 2 ∧ 1 < q ∧ 1 / (q - 1) < a ∧ 4 / (4 - δ ^ 2) < b ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ) := by
  rfl

@[simp, grind =]
theorem tableRow3_iff {δ q a b lam : ℝ} :
    TableRow3 δ q a b lam ↔
      0 < δ ∧ δ < 2 ∧ 1 < q ∧ 1 / (q - 1) < a ∧ 4 / (4 - δ ^ 2) < b ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ := by
  exact Iff.rfl

/-- Parameter region for the fourth regime of the parameter table:
`2 ≤ δ`, `0 < q ≤ 1`, `tableAHat δ q < a ≤ 1 / q`, `tableBHat δ q a < b`,
and `tableLambdaHat δ q b < lam < a / (1 + a * (1 - q)) * δ`. -/
def TableRow4 (δ q a b lam : ℝ) : Prop :=
  2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ tableAHat δ q < a ∧ a ≤ 1 / q ∧ tableBHat δ q a < b ∧
    tableLambdaHat δ q b < lam ∧ lam < a / (1 + a * (1 - q)) * δ

/-- Definitional equality unfolding `TableRow4`. -/
theorem tableRow4_def (δ q a b lam : ℝ) :
    TableRow4 δ q a b lam =
      (2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ tableAHat δ q < a ∧ a ≤ 1 / q ∧ tableBHat δ q a < b ∧
        tableLambdaHat δ q b < lam ∧ lam < a / (1 + a * (1 - q)) * δ) := by
  rfl

@[simp, grind =]
theorem tableRow4_iff {δ q a b lam : ℝ} :
    TableRow4 δ q a b lam ↔
      2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ tableAHat δ q < a ∧ a ≤ 1 / q ∧ tableBHat δ q a < b ∧
        tableLambdaHat δ q b < lam ∧ lam < a / (1 + a * (1 - q)) * δ := by
  exact Iff.rfl

/-- Printed parameter region for the fifth regime of the parameter table (`tableBHat δ q a < b`),
which can yield an empty `lam` interval when `b ≤ δ ^ 2`. -/
def PrintedTableRow5 (δ q a b lam : ℝ) : Prop :=
  2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ tableBHat δ q a < b ∧
    tableLambdaHat δ q b < lam ∧ lam < δ

/-- Definitional equality unfolding `PrintedTableRow5`. -/
theorem printedTableRow5_def (δ q a b lam : ℝ) :
    PrintedTableRow5 δ q a b lam =
      (2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ tableBHat δ q a < b ∧
        tableLambdaHat δ q b < lam ∧ lam < δ) := by
  rfl

@[simp, grind =]
theorem printedTableRow5_iff {δ q a b lam : ℝ} :
    PrintedTableRow5 δ q a b lam ↔
      2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ tableBHat δ q a < b ∧
        tableLambdaHat δ q b < lam ∧ lam < δ := by
  exact Iff.rfl

/-- Repaired parameter region for the fifth regime of the parameter table (`δ ^ 2 < b`):
`2 ≤ δ`, `0 < q ≤ 1`, `1 / q < a`, `δ ^ 2 < b`, and `tableLambdaHat δ q b < lam < δ`. -/
def RepairedTableRow5 (δ q a b lam : ℝ) : Prop :=
  2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ

/-- Definitional equality unfolding `RepairedTableRow5`. -/
theorem repairedTableRow5_def (δ q a b lam : ℝ) :
    RepairedTableRow5 δ q a b lam =
      (2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ) := by
  rfl

@[simp, grind =]
theorem repairedTableRow5_iff {δ q a b lam : ℝ} :
    RepairedTableRow5 δ q a b lam ↔
      2 ≤ δ ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ := by
  exact Iff.rfl

/-- Parameter region for the sixth regime of the parameter table:
`2 ≤ δ`, `1 < q`, `1 / (q - 1) < a`, `δ ^ 2 < b`, and `tableLambdaHat δ q b < lam < δ`. -/
def TableRow6 (δ q a b lam : ℝ) : Prop :=
  2 ≤ δ ∧ 1 < q ∧ 1 / (q - 1) < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ

/-- Definitional equality unfolding `TableRow6`. -/
theorem tableRow6_def (δ q a b lam : ℝ) :
    TableRow6 δ q a b lam =
      (2 ≤ δ ∧ 1 < q ∧ 1 / (q - 1) < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ) := by
  rfl

@[simp, grind =]
theorem tableRow6_iff {δ q a b lam : ℝ} :
    TableRow6 δ q a b lam ↔
      2 ≤ δ ∧ 1 < q ∧ 1 / (q - 1) < a ∧ δ ^ 2 < b ∧ tableLambdaHat δ q b < lam ∧ lam < δ := by
  exact Iff.rfl

/-- Counterexample showing that at `δ = 3`, `q = 1`, `a = 2`, `b = 2`, the `δ, q, a, b`
constraints of `PrintedTableRow5` hold (`tableBHat 3 1 2 = 36 / 19 < 2`), yet
`3 < tableLambdaHat 3 1 2`, so no `lam` satisfies `PrintedTableRow5 3 1 2 2 lam` and no
`s, L, lam` satisfy `TrigaK1 3 s L 2 2 1 lam`. -/
theorem errata_printedTableRow5_empty :
    (2 : ℝ) ≤ 3 ∧ (0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧ 1 / (1 : ℝ) < 2 ∧
      tableBHat 3 1 2 < 2 ∧ (3 : ℝ) < tableLambdaHat 3 1 2 ∧
      (∀ lam : ℝ, ¬ PrintedTableRow5 3 1 2 2 lam) ∧
      (∀ s L lam : ℝ, ¬ TrigaK1 3 s L 2 2 1 lam) := by
  have hbhat : tableBHat 3 1 2 < 2 := by
    rw [tableBHat_def]
    norm_num
  have hlamhat : (3 : ℝ) < tableLambdaHat 3 1 2 := by
    rw [tableLambdaHat_def, lambdaPlus_def]
    have hsqrt_pos : 0 < Real.sqrt (3 ^ 2 + 4 * (1 - 2) / 2) := by
      rw [Real.sqrt_pos]
      norm_num
    exact lt_max_of_lt_right (by linarith)
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, hbhat, hlamhat, ?_, ?_⟩
  · intro lam hrow
    rw [printedTableRow5_iff] at hrow
    linarith [hrow.2.2.2.2.2.1, hrow.2.2.2.2.2.2]
  · intro s L lam hk1
    have hlow : (2 : ℝ) < lam := by
      have h := hk1.lower_lt_lam
      norm_num at h
      exact h
    have hhigh : lam < 3 := hk1.lam_lt_delta
    have hiii : (1 - (2 : ℝ)) / 2 * lam ^ 2 + 3 * lam - 1 < 0 := hk1.cond_iii
    nlinarith

/-! ### Soundness and nonemptiness of the parameter table -/

private lemma cond_ii_of_q_le_one_of_le_inv {δ q a lam : ℝ} (hq0 : 0 < q) (ha_pos : 0 < a)
    (ha_le : a ≤ 1 / q) (hlam : lam < a / (1 + a * (1 - q)) * δ) :
    (1 + a * (1 - q)) * lam - a * δ < 0 := by
  have haq : a * q ≤ 1 := (le_div_iff₀ hq0).mp ha_le
  have hden : 0 < 1 + a * (1 - q) := by
    linarith [show 1 + a * (1 - q) = (1 - a * q) + a by ring]
  have h1 : (1 + a * (1 - q)) * lam < (1 + a * (1 - q)) * (a / (1 + a * (1 - q)) * δ) :=
    mul_lt_mul_of_pos_left hlam hden
  have h2 : (1 + a * (1 - q)) * (a / (1 + a * (1 - q)) * δ) = a * δ := by
    field_simp [hden.ne']
  linarith

private lemma kappa_le_one_of_le_inv {q a : ℝ} (hq0 : 0 < q) (ha_pos : 0 < a)
    (ha_le : a ≤ 1 / q) : a / (1 + a * (1 - q)) ≤ 1 := by
  have haq : a * q ≤ 1 := (le_div_iff₀ hq0).mp ha_le
  have hden : 0 < 1 + a * (1 - q) := by
    linarith [show 1 + a * (1 - q) = (1 - a * q) + a by ring]
  exact (div_le_one hden).mpr (by linarith)

private lemma cond_ii_of_q_le_one_of_inv_lt {δ q a lam : ℝ} (hq0 : 0 < q)
    (ha : 1 / q < a) (hlam_pos : 0 < lam) (hlam_lt : lam < δ) :
    (1 + a * (1 - q)) * lam - a * δ < 0 := by
  have haq : 1 < a * q := (div_lt_iff₀ hq0).mp ha
  have h1 : 1 + a * (1 - q) < a := by linarith
  have ha_pos : 0 < a := lt_trans (div_pos one_pos hq0) ha
  nlinarith

private lemma cond_ii_of_one_lt_q {δ q a lam : ℝ} (hq : 1 < q) (ha : 1 / (q - 1) < a)
    (hlam_pos : 0 < lam) (hδ : 0 < δ) : (1 + a * (1 - q)) * lam - a * δ < 0 := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have ha_pos : 0 < a := lt_trans (div_pos one_pos hqm1) ha
  have haq : 1 < a * (q - 1) := (div_lt_iff₀ hqm1).mp ha
  have hneg : 1 + a * (1 - q) < 0 := by linarith
  nlinarith [mul_neg_of_neg_of_pos hneg hlam_pos, mul_pos ha_pos hδ]

private lemma four_div_four_sub_sq_gt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    1 < 4 / (4 - δ ^ 2) := by
  have h4d : 0 < 4 - δ ^ 2 := sub_pos.mpr (by nlinarith)
  rw [one_lt_div h4d]
  nlinarith

private lemma lambdaPlus_lt_delta_of_sq_lt {δ b : ℝ} (hδ2 : 2 ≤ δ) (hb : δ ^ 2 < b) :
    lambdaPlus δ b < δ := by
  have hδ0 : 0 < δ := by linarith
  have hb1 : 1 < b := lt_of_le_of_lt (by nlinarith) hb
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  have hrhs_pos : 0 < (b - 2) / b * δ :=
    mul_pos (div_pos (by nlinarith) hb0) hδ0
  have hsq_lt : δ ^ 2 + 4 * (1 - b) / b < ((b - 2) / b * δ) ^ 2 := by
    have hdiff : ((b - 2) / b * δ) ^ 2 - (δ ^ 2 + 4 * (1 - b) / b) =
        4 * (b - 1) * (b - δ ^ 2) / b ^ 2 := by
      field_simp [hb0.ne']; ring
    have hpos : 0 < 4 * (b - 1) * (b - δ ^ 2) / b ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hbm1) (sub_pos.mpr hb)) (sq_pos_of_pos hb0)
    linarith
  have hsqrt_lt : Real.sqrt (δ ^ 2 + 4 * (1 - b) / b) < (b - 2) / b * δ := by
    rw [Real.sqrt_lt' hrhs_pos]
    exact hsq_lt
  rw [lambdaPlus_def]
  have hid : δ + (b - 2) / b * δ = 2 * (b - 1) / b * δ := by
    field_simp [hb0.ne']; ring
  have hsum_lt : δ + Real.sqrt (δ ^ 2 + 4 * (1 - b) / b) < 2 * (b - 1) / b * δ := by linarith
  have hpref_pos : 0 < b / (2 * (b - 1)) := div_pos hb0 (mul_pos two_pos hbm1)
  calc
    b / (2 * (b - 1)) * (δ + Real.sqrt (δ ^ 2 + 4 * (1 - b) / b))
        < b / (2 * (b - 1)) * (2 * (b - 1) / b * δ) :=
      mul_lt_mul_of_pos_left hsum_lt hpref_pos
    _ = δ := by field_simp [hb0.ne', hbm1.ne']

private lemma tableLambdaHat_lt_delta {δ q b : ℝ} (hδ2 : 2 ≤ δ) (hq : 0 < q) (hb : δ ^ 2 < b) :
    tableLambdaHat δ q b < δ := by
  have hδ0 : 0 < δ := by linarith
  have h1 : (1 + q) / (2 + q) * δ < δ :=
    mul_lt_of_lt_one_left hδ0 ((div_lt_one (by linarith)).mpr (by linarith))
  rw [tableLambdaHat_def]
  exact max_lt h1 (lambdaPlus_lt_delta_of_sq_lt hδ2 hb)

private lemma one_sub_four_div_sq_lt_one {δ : ℝ} (hδ2 : 2 ≤ δ) :
    0 ≤ 1 - 4 / δ ^ 2 ∧ 1 - 4 / δ ^ 2 < 1 := by
  have hδsq : 4 ≤ δ ^ 2 := by nlinarith
  have hδsq_pos : 0 < δ ^ 2 := by positivity
  refine ⟨sub_nonneg.mpr ((div_le_one hδsq_pos).mpr hδsq), ?_⟩
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδsq_pos]

private lemma tableAHat_lt_inv_q {δ q : ℝ} (hδ2 : 2 ≤ δ) (hq0 : 0 < q) :
    tableAHat δ q < 1 / q := by
  have h1 : (q + 1) / (q ^ 2 + q + 1) < 1 / q := by
    have hden1 : 0 < q ^ 2 + q + 1 := by positivity
    rw [div_lt_div_iff₀ hden1 hq0]
    nlinarith
  obtain ⟨_, hr_lt1⟩ := one_sub_four_div_sq_lt_one hδ2
  set r := Real.sqrt (1 - 4 / δ ^ 2)
  have hr_sqrt_lt : r < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hr_lt1)
  have hden2 : 0 < 2 - (1 + r) * (1 - q) := by
    have : (1 + r) * (1 - q) < 2 * 1 := by
      have : 1 - q < 1 := by linarith
      have : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith
    linarith
  have h2 : (1 + r) / (2 - (1 + r) * (1 - q)) < 1 / q := by
    rw [div_lt_div_iff₀ hden2 hq0]
    nlinarith
  rw [tableAHat_def]
  exact max_lt h1 h2

private lemma cond_i_iii_of_tableLambdaHat_lt {δ q b lam : ℝ} (hδ2 : 2 ≤ δ) (hq0 : 0 < q)
    (hb1 : 1 < b) (hlam_gt : tableLambdaHat δ q b < lam) :
    0 < lam ∧ (1 + q) / (2 + q) * δ < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 := by
  have hδ0 : 0 < δ := by linarith
  have hlam_lower : (1 + q) / (2 + q) * δ < lam :=
    lt_of_le_of_lt (le_max_left _ _) (by rwa [← tableLambdaHat_def])
  have hlam_plus : lambdaPlus δ b < lam :=
    lt_of_le_of_lt (le_max_right _ _) (by rwa [← tableLambdaHat_def])
  have hlam_pos : 0 < lam :=
    lt_trans (mul_pos (div_pos (by linarith) (by linarith)) hδ0) hlam_lower
  have hciii :=
    (quad_cond_iii_iff_of_b_gt_one_of_lt hδ0 hb1 (Or.inl hδ2)).2 (Or.inr hlam_plus) |>.2
  exact ⟨hlam_pos, hlam_lower, hciii⟩

/-- Soundness of the first regime (`TableRow1`) for `TrigaK1`. -/
theorem trigaK1_of_tableRow1 {δ s L a b q lam : ℝ} (h : TableRow1 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [tableRow1_iff] at h
  rcases h with ⟨hδ0, hδ2, hq0, _, ha_gt, ha_le, hb, hlam_gt, hlam_lt⟩
  have ha_pos : 0 < a := lt_trans (div_pos (by linarith) (by positivity)) ha_gt
  have hb1 : 1 < b := (four_div_four_sub_sq_gt_one hδ0 hδ2).trans hb
  have hlam_pos : 0 < lam :=
    lt_trans (mul_pos (div_pos (by linarith) (by linarith)) hδ0) hlam_gt
  have hκ_le : a / (1 + a * (1 - q)) ≤ 1 := kappa_le_one_of_le_inv hq0 ha_pos ha_le
  have hlam_lt_delta : lam < δ := hlam_lt.trans_le (mul_le_of_le_one_left hδ0.le hκ_le)
  have hcii := cond_ii_of_q_le_one_of_le_inv hq0 ha_pos ha_le hlam_lt
  have hciii := (quad_cond_iii_iff_of_b_gt_one_of_gt hδ0 hδ2 hb1 hb).2 hlam_pos |>.2
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_gt,
    hlam_lt_delta, hcii, hciii, hLs⟩

/-- Soundness of the second regime (`TableRow2`) for `TrigaK1`. -/
theorem trigaK1_of_tableRow2 {δ s L a b q lam : ℝ} (h : TableRow2 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [tableRow2_iff] at h
  rcases h with ⟨hδ0, hδ2, hq0, _, ha_gt, hb, hlam_gt, hlam_lt⟩
  have ha_pos : 0 < a := lt_trans (div_pos one_pos hq0) ha_gt
  have hb1 : 1 < b := (four_div_four_sub_sq_gt_one hδ0 hδ2).trans hb
  have hlam_pos : 0 < lam :=
    lt_trans (mul_pos (div_pos (by linarith) (by linarith)) hδ0) hlam_gt
  have hcii := cond_ii_of_q_le_one_of_inv_lt hq0 ha_gt hlam_pos hlam_lt
  have hciii := (quad_cond_iii_iff_of_b_gt_one_of_gt hδ0 hδ2 hb1 hb).2 hlam_pos |>.2
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_gt, hlam_lt,
    hcii, hciii, hLs⟩

/-- Soundness of the third regime (`TableRow3`) for `TrigaK1`. -/
theorem trigaK1_of_tableRow3 {δ s L a b q lam : ℝ} (h : TableRow3 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [tableRow3_iff] at h
  rcases h with ⟨hδ0, hδ2, hq1, ha_gt, hb, hlam_gt, hlam_lt⟩
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have ha_pos : 0 < a := lt_trans (div_pos one_pos (sub_pos.mpr hq1)) ha_gt
  have hb1 : 1 < b := (four_div_four_sub_sq_gt_one hδ0 hδ2).trans hb
  have hlam_pos : 0 < lam :=
    lt_trans (mul_pos (div_pos (by linarith) (by linarith)) hδ0) hlam_gt
  have hcii := cond_ii_of_one_lt_q hq1 ha_gt hlam_pos hδ0
  have hciii := (quad_cond_iii_iff_of_b_gt_one_of_gt hδ0 hδ2 hb1 hb).2 hlam_pos |>.2
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_gt, hlam_lt,
    hcii, hciii, hLs⟩

/-- Soundness of the fourth regime (`TableRow4`) for `TrigaK1`. -/
theorem trigaK1_of_tableRow4 {δ s L a b q lam : ℝ} (h : TableRow4 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [tableRow4_iff] at h
  rcases h with ⟨hδ2, hq0, hq1, ha_gt, ha_le, hb, hlam_gt, hlam_lt⟩
  have hδ0 : 0 < δ := by linarith
  have ha_q_gt : (q + 1) / (q ^ 2 + q + 1) < a :=
    (le_max_left _ _).trans_lt (by rwa [← tableAHat_def])
  have ha_pos : 0 < a := lt_trans (div_pos (by linarith) (by positivity)) ha_q_gt
  have hden : 0 < 1 + a * (1 - q) := by nlinarith
  set κ := a / (1 + a * (1 - q))
  obtain ⟨hr_nonneg, _⟩ := one_sub_four_div_sq_lt_one hδ2
  set r := Real.sqrt (1 - 4 / δ ^ 2)
  have hκ_gt_r : (1 + r) / 2 < κ := by
    have ha_r_gt : (1 + r) / (2 - (1 + r) * (1 - q)) < a :=
      (le_max_right _ _).trans_lt (by rwa [← tableAHat_def])
    have hr_lt1 : r < 1 := Real.sqrt_lt' one_pos |>.mpr (by
      have hδsq_pos : 0 < δ ^ 2 := by positivity
      linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδsq_pos])
    have hden_r : 0 < 2 - (1 + r) * (1 - q) := by nlinarith
    have hcross : 1 + r < a * (2 - (1 + r) * (1 - q)) := (div_lt_iff₀ hden_r).mp ha_r_gt
    have hκ_cross : (1 + r) * (1 + a * (1 - q)) < 2 * a := by linarith
    exact (div_lt_div_iff₀ two_pos hden).mpr (by linarith)
  have hκ_half : 1 / 2 < κ :=
    lt_of_le_of_lt (by linarith [Real.sqrt_nonneg (1 - 4 / δ ^ 2)]) hκ_gt_r
  have hκ_poly : 0 < δ ^ 2 * κ * (κ - 1) + 1 := by
    have hsq_r : r ^ 2 = 1 - 4 / δ ^ 2 := Real.sq_sqrt hr_nonneg
    have hκ_diff : (1 - 4 / δ ^ 2) / 4 < (κ - 1 / 2) ^ 2 := by
      have hpos1 : 0 ≤ r / 2 := div_nonneg (Real.sqrt_nonneg _) two_pos.le
      have hlt1 : r / 2 < κ - 1 / 2 := by linarith
      nlinarith [hsq_r]
    have hid : δ ^ 2 * κ * (κ - 1) + 1 = δ ^ 2 * ((κ - 1 / 2) ^ 2 - (1 - 4 / δ ^ 2) / 4) := by
      have hδne : δ ≠ 0 := hδ0.ne'
      field_simp [hδne]; ring
    rw [hid]
    exact mul_pos (sq_pos_of_pos hδ0) (sub_pos.mpr hκ_diff)
  have hbhat_eq : tableBHat δ q a = (κ * δ) ^ 2 / (δ ^ 2 * κ * (κ - 1) + 1) := by
    rw [tableBHat_def]
    have hid_den : δ ^ 2 * a * (a * q - 1) + (1 + a * (1 - q)) ^ 2 =
        (δ ^ 2 * κ * (κ - 1) + 1) * (1 + a * (1 - q)) ^ 2 := by
      simp only [κ]
      field_simp [hden.ne']
      ring
    have hid_num : (a * δ) ^ 2 = (κ * δ) ^ 2 * (1 + a * (1 - q)) ^ 2 := by
      simp only [κ]
      field_simp [hden.ne']
    rw [hid_num, hid_den]
    exact mul_div_mul_right _ _ (pow_ne_zero 2 hden.ne')
  have hbhat_gt_one : 1 < tableBHat δ q a := by
    rw [hbhat_eq, one_lt_div hκ_poly]
    have hδsq : 4 ≤ δ ^ 2 := by nlinarith
    nlinarith
  have hb1 : 1 < b := hbhat_gt_one.trans hb
  obtain ⟨hlam_pos, hlam_lower, hciii⟩ := cond_i_iii_of_tableLambdaHat_lt hδ2 hq0 hb1 hlam_gt
  have hκ_le : κ ≤ 1 := kappa_le_one_of_le_inv hq0 ha_pos ha_le
  have hlam_lt_delta : lam < δ := hlam_lt.trans_le (mul_le_of_le_one_left hδ0.le hκ_le)
  have hcii := cond_ii_of_q_le_one_of_le_inv hq0 ha_pos ha_le hlam_lt
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_lower,
    hlam_lt_delta, hcii, hciii, hLs⟩

/-- Soundness of the repaired fifth regime (`RepairedTableRow5`, `δ ^ 2 < b`) for `TrigaK1`. -/
theorem trigaK1_of_repairedTableRow5 {δ s L a b q lam : ℝ} (h : RepairedTableRow5 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [repairedTableRow5_iff] at h
  rcases h with ⟨hδ2, hq0, _, ha_gt, hb, hlam_gt, hlam_lt⟩
  have hδ0 : 0 < δ := by linarith
  have ha_pos : 0 < a := lt_trans (div_pos one_pos hq0) ha_gt
  have hb1 : 1 < b := lt_of_le_of_lt (by nlinarith) hb
  obtain ⟨hlam_pos, hlam_lower, hciii⟩ := cond_i_iii_of_tableLambdaHat_lt hδ2 hq0 hb1 hlam_gt
  have hcii := cond_ii_of_q_le_one_of_inv_lt hq0 ha_gt hlam_pos hlam_lt
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_lower, hlam_lt,
    hcii, hciii, hLs⟩

/-- Soundness of the sixth regime (`TableRow6`) for `TrigaK1`. -/
theorem trigaK1_of_tableRow6 {δ s L a b q lam : ℝ} (h : TableRow6 δ q a b lam)
    (hLs : L * s < q / (q + 1)) : TrigaK1 δ s L a b q lam := by
  rw [tableRow6_iff] at h
  rcases h with ⟨hδ2, hq1, ha_gt, hb, hlam_gt, hlam_lt⟩
  have hδ0 : 0 < δ := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have ha_pos : 0 < a := lt_trans (div_pos one_pos (sub_pos.mpr hq1)) ha_gt
  have hb1 : 1 < b := lt_of_le_of_lt (by nlinarith) hb
  obtain ⟨hlam_pos, hlam_lower, hciii⟩ := cond_i_iii_of_tableLambdaHat_lt hδ2 hq0 hb1 hlam_gt
  have hcii := cond_ii_of_one_lt_q hq1 ha_gt hlam_pos hδ0
  exact trigaK1_iff.mpr ⟨hδ0, ha_pos, zero_lt_one.trans hb1, hq0, hlam_pos, hlam_lower, hlam_lt,
    hcii, hciii, hLs⟩

/-- Nonemptiness of `TableRow1` for any `0 < δ < 2` and `0 < q ≤ 1`. -/
theorem exists_tableRow1 {δ q : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ a b lam, TableRow1 δ q a b lam := by
  refine ⟨1 / q, 4 / (4 - δ ^ 2) + 1, ((1 + q) / (2 + q) * δ + δ) / 2, ?_⟩
  have h1 : (q + 1) / (q ^ 2 + q + 1) < 1 / q := by
    have hden : 0 < q ^ 2 + q + 1 := by positivity
    rw [div_lt_div_iff₀ hden hq0]
    nlinarith
  have hden_a : 1 + (1 / q) * (1 - q) = 1 / q := by
    field_simp [hq0.ne']; ring
  have hdiv_a : (1 / q) / (1 + (1 / q) * (1 - q)) * δ = δ := by
    rw [hden_a, div_self (div_pos one_pos hq0).ne', one_mul]
  have hlow_lt : (1 + q) / (2 + q) * δ < δ :=
    mul_lt_of_lt_one_left hδ0 ((div_lt_one (by linarith)).mpr (by linarith))
  rw [tableRow1_iff]
  refine ⟨hδ0, hδ2, hq0, hq1, h1, le_rfl, by linarith, by linarith, ?_⟩
  rw [hdiv_a]
  linarith

/-- Nonemptiness of `TableRow2` for any `0 < δ < 2` and `0 < q ≤ 1`. -/
theorem exists_tableRow2 {δ q : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ a b lam, TableRow2 δ q a b lam := by
  have hlow_lt : (1 + q) / (2 + q) * δ < δ :=
    mul_lt_of_lt_one_left hδ0 ((div_lt_one (by linarith)).mpr (by linarith))
  refine ⟨1 / q + 1, 4 / (4 - δ ^ 2) + 1, ((1 + q) / (2 + q) * δ + δ) / 2, ?_⟩
  rw [tableRow2_iff]
  exact ⟨hδ0, hδ2, hq0, hq1, by linarith, by linarith, by linarith, by linarith⟩

/-- Nonemptiness of `TableRow3` for any `0 < δ < 2` and `1 < q`. -/
theorem exists_tableRow3 {δ q : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (hq1 : 1 < q) :
    ∃ a b lam, TableRow3 δ q a b lam := by
  have hlow_lt : (1 + q) / (2 + q) * δ < δ :=
    mul_lt_of_lt_one_left hδ0 ((div_lt_one (by linarith)).mpr (by linarith))
  refine ⟨1 / (q - 1) + 1, 4 / (4 - δ ^ 2) + 1, ((1 + q) / (2 + q) * δ + δ) / 2, ?_⟩
  rw [tableRow3_iff]
  exact ⟨hδ0, hδ2, hq1, by linarith, by linarith, by linarith, by linarith⟩

/-- Nonemptiness of `TableRow4` for any `2 ≤ δ` and `0 < q ≤ 1`. -/
theorem exists_tableRow4 {δ q : ℝ} (hδ2 : 2 ≤ δ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ a b lam, TableRow4 δ q a b lam := by
  refine ⟨1 / q, δ ^ 2 + 1, (tableLambdaHat δ q (δ ^ 2 + 1) + δ) / 2, ?_⟩
  have hb_gt : δ ^ 2 < δ ^ 2 + 1 := by linarith
  have hbhat_eq : tableBHat δ q (1 / q) = δ ^ 2 := by
    rw [tableBHat_def]
    have hqne : q ≠ 0 := hq0.ne'
    field_simp [hqne]
    ring
  have hdiv_a : (1 / q) / (1 + (1 / q) * (1 - q)) * δ = δ := by
    have hqne : q ≠ 0 := hq0.ne'
    field_simp [hqne]
    ring
  have hlam_lt : tableLambdaHat δ q (δ ^ 2 + 1) < δ :=
    tableLambdaHat_lt_delta hδ2 hq0 hb_gt
  rw [tableRow4_iff]
  refine ⟨hδ2, hq0, hq1, tableAHat_lt_inv_q hδ2 hq0, le_rfl, by linarith [hbhat_eq],
    by linarith, ?_⟩
  rw [hdiv_a]
  linarith

/-- Nonemptiness of `RepairedTableRow5` (`δ ^ 2 < b`) for any `2 ≤ δ` and `0 < q ≤ 1`. -/
theorem exists_repairedTableRow5 {δ q : ℝ} (hδ2 : 2 ≤ δ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ a b lam, RepairedTableRow5 δ q a b lam := by
  have hb_gt : δ ^ 2 < δ ^ 2 + 1 := by linarith
  have hlam_lt : tableLambdaHat δ q (δ ^ 2 + 1) < δ :=
    tableLambdaHat_lt_delta hδ2 hq0 hb_gt
  refine ⟨1 / q + 1, δ ^ 2 + 1, (tableLambdaHat δ q (δ ^ 2 + 1) + δ) / 2, ?_⟩
  rw [repairedTableRow5_iff]
  exact ⟨hδ2, hq0, hq1, by linarith, hb_gt, by linarith, by linarith⟩

/-- Nonemptiness of `TableRow6` for any `2 ≤ δ` and `1 < q`. -/
theorem exists_tableRow6 {δ q : ℝ} (hδ2 : 2 ≤ δ) (hq1 : 1 < q) :
    ∃ a b lam, TableRow6 δ q a b lam := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hb_gt : δ ^ 2 < δ ^ 2 + 1 := by linarith
  have hlam_lt : tableLambdaHat δ q (δ ^ 2 + 1) < δ :=
    tableLambdaHat_lt_delta hδ2 hq0 hb_gt
  refine ⟨1 / (q - 1) + 1, δ ^ 2 + 1, (tableLambdaHat δ q (δ ^ 2 + 1) + δ) / 2, ?_⟩
  rw [tableRow6_iff]
  exact ⟨hδ2, hq1, by linarith, hb_gt, by linarith, by linarith⟩

/-! ### Parameter selection and step-size remark -/

/-- For any `δ > 0`, `q > 0`, and `L, s : ℝ` satisfying `L * s < q / (q + 1)`, there exist
parameters `a, b, lam` satisfying `TrigaK1`. -/
theorem exists_trigaK1_of_mul_lt_div {δ q L s : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hLs : L * s < q / (q + 1)) : ∃ a b lam, TrigaK1 δ s L a b q lam := by
  by_cases hδ2 : δ < 2
  · by_cases hq1 : q ≤ 1
    · obtain ⟨a, b, lam, hrow⟩ := exists_tableRow1 hδ hδ2 hq hq1
      exact ⟨a, b, lam, trigaK1_of_tableRow1 hrow hLs⟩
    · obtain ⟨a, b, lam, hrow⟩ := exists_tableRow3 hδ hδ2 (lt_of_not_ge hq1)
      exact ⟨a, b, lam, trigaK1_of_tableRow3 hrow hLs⟩
  · have hδ2' : 2 ≤ δ := le_of_not_gt hδ2
    by_cases hq1 : q ≤ 1
    · obtain ⟨a, b, lam, hrow⟩ := exists_tableRow4 hδ2' hq hq1
      exact ⟨a, b, lam, trigaK1_of_tableRow4 hrow hLs⟩
    · obtain ⟨a, b, lam, hrow⟩ := exists_tableRow6 hδ2' (lt_of_not_ge hq1)
      exact ⟨a, b, lam, trigaK1_of_tableRow6 hrow hLs⟩

/-- For any `δ > 0` and `L, s : ℝ` satisfying `L * s < 1`, there exist parameters
`a, b, q, lam` with `1 < q` and `TrigaK1 δ s L a b q lam`. -/
theorem exists_trigaK1_of_mul_lt_one {δ L s : ℝ} (hδ : 0 < δ) (hLs : L * s < 1) :
    ∃ a b q lam, 1 < q ∧ TrigaK1 δ s L a b q lam := by
  have h1m : 0 < 1 - L * s := sub_pos.mpr hLs
  let q : ℝ := 1 + 1 / (1 - L * s)
  have hq1 : 1 < q := lt_add_of_pos_right 1 (div_pos one_pos h1m)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hLs_q : L * s < q / (q + 1) := by
    have hq1_pos : 0 < q + 1 := by linarith
    have hmul : 1 < (1 - L * s) * (q + 1) := by
      have hgt : 1 / (1 - L * s) < q + 1 := by dsimp [q]; linarith
      calc
        1 = (1 - L * s) * (1 / (1 - L * s)) := by field_simp [h1m.ne']
        _ < (1 - L * s) * (q + 1) := mul_lt_mul_of_pos_left hgt h1m
    rw [lt_div_iff₀ hq1_pos]
    linarith
  obtain ⟨a, b, lam, hK1⟩ := exists_trigaK1_of_mul_lt_div hδ hq0 hLs_q
  exact ⟨a, b, q, lam, hq1, hK1⟩

end

end Papers.arxiv_2601_23035
