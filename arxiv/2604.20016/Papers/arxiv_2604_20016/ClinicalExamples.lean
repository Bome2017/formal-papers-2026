module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beibei Li, Wenge Guo, "Weighted Holm
   Procedures: Theory, Properties, and Recommendations", arXiv:2604.20016 (v1),
   https://arxiv.org/abs/2604.20016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20016.AdjustedPValues

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 8: Real Data Analysis and Clinical Examples

Formalizes the two clinical trial adjusted-$p$-value case studies in Section 8 (`\label{realdata}`)
of Li and Guo, *Weighted Holm Procedures: Theory, Properties, and Recommendations*
(`arXiv:2604.20016v1`).

## Main declarations

- ARDS clinical trial four-endpoint example: `ardsWeight`, `ardsPValue`, `ardsWeight_pos`,
  `ardsRawPerm`, `ardsWeightedPerm`, `rawSort_ards`, `weightedSort_ards`,
  `whpAdjustedPValue_ards`, `wapAdjustedPValue_ards`, `rejectSets_ards`.
- Type 2 diabetes six-hypothesis trial example: `diabetesWeight`, `diabetesPValue`,
  `diabetesWeight_pos`, `diabetesRawPerm`, `diabetesWeightedPerm`, `rawSort_diabetes`,
  `weightedSort_diabetes`, `whpAdjustedPValue_diabetes`, `wapAdjustedPValue_diabetes`,
  `rejectSets_diabetes`.

## Source correspondence

From `WHP_R1.tex`:
- Section 8.1 and Table 1 (`\label{tab:table1}`, lines 623–657): ARDS clinical trial with weights
  $w = (0.9, 0.1, 0.5, 0.5)$ and raw $p$-values $p = (0.024, 0.003, 0.026, 0.002)$
  (`ardsWeight`, `ardsPValue`, `ardsWeight_pos`, `ardsRawPerm`, `ardsWeightedPerm`,
  `rawSort_ards`, `weightedSort_ards`, `whpAdjustedPValue_ards`, `wapAdjustedPValue_ards`,
  `rejectSets_ards`).
- Section 8.2 and Table 2 (`\label{tab:table2}`, lines 659–685): Type 2 diabetes trial with weights
  $w = (6, 6, 5, 4, 2, 1)$ and raw $p$-values $p = (0.011, 0.023, 0.006, 0.018, 0.042, 0.088)$
  (`diabetesWeight`, `diabetesPValue`, `diabetesWeight_pos`, `diabetesRawPerm`,
  `diabetesWeightedPerm`, `rawSort_diabetes`, `weightedSort_diabetes`,
  `whpAdjustedPValue_diabetes`, `wapAdjustedPValue_diabetes`, `rejectSets_diabetes`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2604_20016

/-! ### ARDS Clinical Trial Four-Endpoint Case Study -/

/-- The pre-specified endpoint weights $w = (0.9, 0.1, 0.5, 0.5)$ for the ARDS trial. -/
noncomputable def ardsWeight : Fin 4 → ℝ := ![9 / 10, 1 / 10, 5 / 10, 5 / 10]

theorem ardsWeight_def : ardsWeight = ![9 / 10, 1 / 10, 5 / 10, 5 / 10] := by
  unfold ardsWeight; rfl

/-- The raw $p$-values $p = (0.024, 0.003, 0.026, 0.002)$ for the ARDS trial. -/
noncomputable def ardsPValue : Fin 4 → ℝ := ![24 / 1000, 3 / 1000, 26 / 1000, 2 / 1000]

theorem ardsPValue_def : ardsPValue = ![24 / 1000, 3 / 1000, 26 / 1000, 2 / 1000] := by
  unfold ardsPValue; rfl

theorem ardsWeight_pos (i : Fin 4) : 0 < ardsWeight i := by
  rw [ardsWeight_def]
  fin_cases i <;> norm_num

/-- Explicit raw $p$-value sorting permutation `![3, 1, 0, 2]` on `Fin 4` for the ARDS trial. -/
def ardsRawPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 1, 0, 2]
  invFun := ![2, 1, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem ardsRawPerm_apply (i : Fin 4) : ardsRawPerm i = ![3, 1, 0, 2] i := by
  unfold ardsRawPerm; rfl

@[simp]
theorem ardsRawPerm_symm_apply (i : Fin 4) : ardsRawPerm.symm i = ![2, 1, 3, 0] i := by
  unfold ardsRawPerm; rfl

/-- Explicit weighted $p$-value sorting permutation `![3, 0, 1, 2]` on `Fin 4` for the ARDS
trial. -/
def ardsWeightedPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem ardsWeightedPerm_apply (i : Fin 4) : ardsWeightedPerm i = ![3, 0, 1, 2] i := by
  unfold ardsWeightedPerm; rfl

@[simp]
theorem ardsWeightedPerm_symm_apply (i : Fin 4) : ardsWeightedPerm.symm i = ![1, 2, 3, 0] i := by
  unfold ardsWeightedPerm; rfl

theorem rawSort_ards : rawSort ardsPValue = ardsRawPerm := by
  symm
  refine eq_rawSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, ardsRawPerm_apply, ardsPValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

theorem weightedSort_ards : weightedSort ardsWeight ardsPValue = ardsWeightedPerm := by
  symm
  refine eq_weightedSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, weightedPValue_apply, ardsWeightedPerm_apply, ardsWeight_def,
    ardsPValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

/-- Under WHP, the adjusted weighted $p$-values for the ARDS trial are
$\tilde{P}^{\,\mathrm{adj}} = (0.040, 0.040, 0.040, 0.008)$. -/
theorem whpAdjustedPValue_ards :
    whpAdjustedPValue ardsWeight ardsPValue = ![40 / 1000, 40 / 1000, 40 / 1000, 8 / 1000] := by
  have htail3 : tailWeightSum ardsWeight ardsWeightedPerm 3 = 5 / 10 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, tailWeightSum_last, ardsWeightedPerm_apply,
      ardsWeight_def]
    norm_num
  have htail2 : tailWeightSum ardsWeight ardsWeightedPerm 2 = 6 / 10 := by
    rw [show (2 : Fin 4) = Fin.castSucc 2 from rfl, tailWeightSum_castSucc,
      show Fin.succ (2 : Fin 3) = 3 from rfl, htail3, ardsWeightedPerm_apply, ardsWeight_def]
    norm_num
  have htail1 : tailWeightSum ardsWeight ardsWeightedPerm 1 = 15 / 10 := by
    rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 3) = 2 from rfl, htail2, ardsWeightedPerm_apply, ardsWeight_def]
    norm_num
  have htail0 : tailWeightSum ardsWeight ardsWeightedPerm 0 = 2 := by
    rw [show (0 : Fin 4) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 3) = 1 from rfl, htail1, ardsWeightedPerm_apply, ardsWeight_def]
    norm_num
  have hstep0 : stepProduct ardsWeight ardsPValue ardsWeightedPerm 0 = 8 / 1000 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, ardsWeightedPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep1 : stepProduct ardsWeight ardsPValue ardsWeightedPerm 1 = 40 / 1000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, ardsWeightedPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep2 : stepProduct ardsWeight ardsPValue ardsWeightedPerm 2 = 18 / 1000 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, ardsWeightedPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep3 : stepProduct ardsWeight ardsPValue ardsWeightedPerm 3 = 26 / 1000 := by
    rw [stepProduct_apply, htail3, weightedPValue_apply, ardsWeightedPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsWeightedPerm 0 =
      8 / 1000 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsWeightedPerm 1 =
      40 / 1000 := by
    rw [show (1 : Fin 4) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.castSucc (0 : Fin 3) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsWeightedPerm 2 =
      40 / 1000 := by
    rw [show (2 : Fin 4) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 3) = 2 from rfl, show Fin.castSucc (1 : Fin 3) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  have hadj3 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsWeightedPerm 3 =
      40 / 1000 := by
    rw [show (3 : Fin 4) = Fin.succ 2 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (2 : Fin 3) = 3 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl,
      hstep3, hadj2]
    norm_num
  ext i
  rw [whpAdjustedPValue_apply, adjustedPValueWithPerm_apply, weightedSort_ards,
    ardsWeightedPerm_symm_apply]
  fin_cases i
  · exact hadj1
  · exact hadj2
  · exact hadj3
  · exact hadj0

/-- Under WAP, the adjusted $p$-values for the ARDS trial are
$P^{\,\mathrm{adj}} = (0.045, 0.045, 0.045, 0.008)$. -/
theorem wapAdjustedPValue_ards :
    wapAdjustedPValue ardsWeight ardsPValue = ![45 / 1000, 45 / 1000, 45 / 1000, 8 / 1000] := by
  have htail3 : tailWeightSum ardsWeight ardsRawPerm 3 = 5 / 10 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, tailWeightSum_last, ardsRawPerm_apply,
      ardsWeight_def]
    norm_num
  have htail2 : tailWeightSum ardsWeight ardsRawPerm 2 = 14 / 10 := by
    rw [show (2 : Fin 4) = Fin.castSucc 2 from rfl, tailWeightSum_castSucc,
      show Fin.succ (2 : Fin 3) = 3 from rfl, htail3, ardsRawPerm_apply, ardsWeight_def]
    norm_num
  have htail1 : tailWeightSum ardsWeight ardsRawPerm 1 = 15 / 10 := by
    rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 3) = 2 from rfl, htail2, ardsRawPerm_apply, ardsWeight_def]
    norm_num
  have htail0 : tailWeightSum ardsWeight ardsRawPerm 0 = 2 := by
    rw [show (0 : Fin 4) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 3) = 1 from rfl, htail1, ardsRawPerm_apply, ardsWeight_def]
    norm_num
  have hstep0 : stepProduct ardsWeight ardsPValue ardsRawPerm 0 = 8 / 1000 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, ardsRawPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep1 : stepProduct ardsWeight ardsPValue ardsRawPerm 1 = 45 / 1000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, ardsRawPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep2 : stepProduct ardsWeight ardsPValue ardsRawPerm 2 = 112 / 3000 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, ardsRawPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hstep3 : stepProduct ardsWeight ardsPValue ardsRawPerm 3 = 26 / 1000 := by
    rw [stepProduct_apply, htail3, weightedPValue_apply, ardsRawPerm_apply, ardsWeight_def,
      ardsPValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsRawPerm 0 =
      8 / 1000 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsRawPerm 1 =
      45 / 1000 := by
    rw [show (1 : Fin 4) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.castSucc (0 : Fin 3) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsRawPerm 2 =
      45 / 1000 := by
    rw [show (2 : Fin 4) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 3) = 2 from rfl, show Fin.castSucc (1 : Fin 3) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  have hadj3 : orderedAdjustedPValueWithPerm ardsWeight ardsPValue ardsRawPerm 3 =
      45 / 1000 := by
    rw [show (3 : Fin 4) = Fin.succ 2 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (2 : Fin 3) = 3 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl,
      hstep3, hadj2]
    norm_num
  ext i
  rw [wapAdjustedPValue_apply, adjustedPValueWithPerm_apply, rawSort_ards, ardsRawPerm_symm_apply]
  fin_cases i
  · exact hadj2
  · exact hadj1
  · exact hadj3
  · exact hadj0

/-- In the ARDS trial, both WHP and WAP reject all four hypotheses at $\alpha = 0.05$, while WHP
yields strictly smaller adjusted $p$-values on $H_1, H_2, H_3$. -/
theorem rejectSets_ards :
    whpRejectSet ardsWeight (5 / 100) ardsPValue = Finset.univ ∧
    wapRejectSet ardsWeight (5 / 100) ardsPValue = Finset.univ ∧
    (∀ i : Fin 4, i ≠ 3 →
      whpAdjustedPValue ardsWeight ardsPValue i <
        wapAdjustedPValue ardsWeight ardsPValue i) := by
  have hα : (5 / 100 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [← whpAdjustedPValue_le_iff_mem_whpRejectSet ardsWeight_pos i hα, whpAdjustedPValue_ards]
    fin_cases i <;> simp <;> norm_num
  · ext i
    rw [← wapAdjustedPValue_le_iff_mem_wapRejectSet ardsWeight_pos i hα, wapAdjustedPValue_ards]
    fin_cases i <;> simp <;> norm_num
  · intro i hi
    rw [whpAdjustedPValue_ards, wapAdjustedPValue_ards]
    fin_cases i <;> (try contradiction) <;> simp <;> norm_num

/-! ### Type 2 Diabetes Clinical Trial Six-Hypothesis Case Study -/

/-- The pre-specified weights $w = (6, 6, 5, 4, 2, 1)$ for the Type 2 diabetes trial. -/
def diabetesWeight : Fin 6 → ℝ := ![6, 6, 5, 4, 2, 1]

theorem diabetesWeight_def : diabetesWeight = ![6, 6, 5, 4, 2, 1] := by
  unfold diabetesWeight; rfl

/-- The raw $p$-values $p = (0.011, 0.023, 0.006, 0.018, 0.042, 0.088)$ for the Type 2 diabetes
trial. -/
noncomputable def diabetesPValue : Fin 6 → ℝ :=
  ![11 / 1000, 23 / 1000, 6 / 1000, 18 / 1000, 42 / 1000, 88 / 1000]

theorem diabetesPValue_def :
    diabetesPValue = ![11 / 1000, 23 / 1000, 6 / 1000, 18 / 1000, 42 / 1000, 88 / 1000] := by
  unfold diabetesPValue; rfl

theorem diabetesWeight_pos (i : Fin 6) : 0 < diabetesWeight i := by
  rw [diabetesWeight_def]
  fin_cases i <;> norm_num

/-- Explicit raw $p$-value sorting permutation `![2, 0, 3, 1, 4, 5]` on `Fin 6` for the Type 2
diabetes trial. -/
def diabetesRawPerm : Equiv.Perm (Fin 6) where
  toFun := ![2, 0, 3, 1, 4, 5]
  invFun := ![1, 3, 0, 2, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem diabetesRawPerm_apply (i : Fin 6) :
    diabetesRawPerm i = ![2, 0, 3, 1, 4, 5] i := by
  unfold diabetesRawPerm; rfl

@[simp]
theorem diabetesRawPerm_symm_apply (i : Fin 6) :
    diabetesRawPerm.symm i = ![1, 3, 0, 2, 4, 5] i := by
  unfold diabetesRawPerm; rfl

/-- Explicit weighted $p$-value sorting permutation `![2, 0, 1, 3, 4, 5]` on `Fin 6` for the
Type 2 diabetes trial. -/
def diabetesWeightedPerm : Equiv.Perm (Fin 6) where
  toFun := ![2, 0, 1, 3, 4, 5]
  invFun := ![1, 2, 0, 3, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem diabetesWeightedPerm_apply (i : Fin 6) :
    diabetesWeightedPerm i = ![2, 0, 1, 3, 4, 5] i := by
  unfold diabetesWeightedPerm; rfl

@[simp]
theorem diabetesWeightedPerm_symm_apply (i : Fin 6) :
    diabetesWeightedPerm.symm i = ![1, 2, 0, 3, 4, 5] i := by
  unfold diabetesWeightedPerm; rfl

theorem rawSort_diabetes : rawSort diabetesPValue = diabetesRawPerm := by
  symm
  refine eq_rawSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, diabetesRawPerm_apply, diabetesPValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

theorem weightedSort_diabetes :
    weightedSort diabetesWeight diabetesPValue = diabetesWeightedPerm := by
  symm
  refine eq_weightedSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, weightedPValue_apply, diabetesWeightedPerm_apply,
    diabetesWeight_def, diabetesPValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

/-- Under WHP, the exact adjusted weighted $p$-values for the Type 2 diabetes trial are
$(\frac{209}{6000}, \frac{299}{6000}, \frac{288}{10000}, \frac{299}{6000}, \frac{63}{1000},
\frac{88}{1000})$. -/
theorem whpAdjustedPValue_diabetes :
    whpAdjustedPValue diabetesWeight diabetesPValue =
      ![209 / 6000, 299 / 6000, 288 / 10000, 299 / 6000, 63 / 1000, 88 / 1000] := by
  have htail5 : tailWeightSum diabetesWeight diabetesWeightedPerm 5 = 1 := by
    rw [show (5 : Fin 6) = Fin.last 5 from rfl, tailWeightSum_last, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail4 : tailWeightSum diabetesWeight diabetesWeightedPerm 4 = 3 := by
    rw [show (4 : Fin 6) = Fin.castSucc 4 from rfl, tailWeightSum_castSucc,
      show Fin.succ (4 : Fin 5) = 5 from rfl, htail5, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail3 : tailWeightSum diabetesWeight diabetesWeightedPerm 3 = 7 := by
    rw [show (3 : Fin 6) = Fin.castSucc 3 from rfl, tailWeightSum_castSucc,
      show Fin.succ (3 : Fin 5) = 4 from rfl, htail4, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail2 : tailWeightSum diabetesWeight diabetesWeightedPerm 2 = 13 := by
    rw [show (2 : Fin 6) = Fin.castSucc 2 from rfl, tailWeightSum_castSucc,
      show Fin.succ (2 : Fin 5) = 3 from rfl, htail3, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail1 : tailWeightSum diabetesWeight diabetesWeightedPerm 1 = 19 := by
    rw [show (1 : Fin 6) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 5) = 2 from rfl, htail2, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail0 : tailWeightSum diabetesWeight diabetesWeightedPerm 0 = 24 := by
    rw [show (0 : Fin 6) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 5) = 1 from rfl, htail1, diabetesWeightedPerm_apply,
      diabetesWeight_def]
    norm_num
  have hstep0 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 0 =
      288 / 10000 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hstep1 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 1 =
      209 / 6000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hstep2 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 2 =
      299 / 6000 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hstep3 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 3 =
      315 / 10000 := by
    rw [stepProduct_apply, htail3, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hstep4 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 4 =
      63 / 1000 := by
    rw [stepProduct_apply, htail4, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hstep5 : stepProduct diabetesWeight diabetesPValue diabetesWeightedPerm 5 =
      88 / 1000 := by
    rw [stepProduct_apply, htail5, weightedPValue_apply, diabetesWeightedPerm_apply,
      diabetesWeight_def, diabetesPValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 0 = 288 / 10000 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 1 = 209 / 6000 := by
    rw [show (1 : Fin 6) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 5) = 1 from rfl, show Fin.castSucc (0 : Fin 5) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 2 = 299 / 6000 := by
    rw [show (2 : Fin 6) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 5) = 2 from rfl, show Fin.castSucc (1 : Fin 5) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  have hadj3 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 3 = 299 / 6000 := by
    rw [show (3 : Fin 6) = Fin.succ 2 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (2 : Fin 5) = 3 from rfl, show Fin.castSucc (2 : Fin 5) = 2 from rfl,
      hstep3, hadj2]
    norm_num
  have hadj4 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 4 = 63 / 1000 := by
    rw [show (4 : Fin 6) = Fin.succ 3 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (3 : Fin 5) = 4 from rfl, show Fin.castSucc (3 : Fin 5) = 3 from rfl,
      hstep4, hadj3]
    norm_num
  have hadj5 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesWeightedPerm 5 = 88 / 1000 := by
    rw [show (5 : Fin 6) = Fin.succ 4 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (4 : Fin 5) = 5 from rfl, show Fin.castSucc (4 : Fin 5) = 4 from rfl,
      hstep5, hadj4]
    norm_num
  ext i
  rw [whpAdjustedPValue_apply, adjustedPValueWithPerm_apply, weightedSort_diabetes,
    diabetesWeightedPerm_symm_apply]
  fin_cases i
  · exact hadj1
  · exact hadj2
  · exact hadj0
  · exact hadj3
  · exact hadj4
  · exact hadj5

/-- Under WAP, the exact adjusted $p$-values for the Type 2 diabetes trial are
$(\frac{209}{6000}, \frac{585}{10000}, \frac{288}{10000}, \frac{585}{10000}, \frac{63}{1000},
\frac{88}{1000})$. -/
theorem wapAdjustedPValue_diabetes :
    wapAdjustedPValue diabetesWeight diabetesPValue =
      ![209 / 6000, 585 / 10000, 288 / 10000, 585 / 10000, 63 / 1000, 88 / 1000] := by
  have htail5 : tailWeightSum diabetesWeight diabetesRawPerm 5 = 1 := by
    rw [show (5 : Fin 6) = Fin.last 5 from rfl, tailWeightSum_last, diabetesRawPerm_apply,
      diabetesWeight_def]
    norm_num
  have htail4 : tailWeightSum diabetesWeight diabetesRawPerm 4 = 3 := by
    rw [show (4 : Fin 6) = Fin.castSucc 4 from rfl, tailWeightSum_castSucc,
      show Fin.succ (4 : Fin 5) = 5 from rfl, htail5, diabetesRawPerm_apply, diabetesWeight_def]
    norm_num
  have htail3 : tailWeightSum diabetesWeight diabetesRawPerm 3 = 9 := by
    rw [show (3 : Fin 6) = Fin.castSucc 3 from rfl, tailWeightSum_castSucc,
      show Fin.succ (3 : Fin 5) = 4 from rfl, htail4, diabetesRawPerm_apply, diabetesWeight_def]
    norm_num
  have htail2 : tailWeightSum diabetesWeight diabetesRawPerm 2 = 13 := by
    rw [show (2 : Fin 6) = Fin.castSucc 2 from rfl, tailWeightSum_castSucc,
      show Fin.succ (2 : Fin 5) = 3 from rfl, htail3, diabetesRawPerm_apply, diabetesWeight_def]
    norm_num
  have htail1 : tailWeightSum diabetesWeight diabetesRawPerm 1 = 19 := by
    rw [show (1 : Fin 6) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 5) = 2 from rfl, htail2, diabetesRawPerm_apply, diabetesWeight_def]
    norm_num
  have htail0 : tailWeightSum diabetesWeight diabetesRawPerm 0 = 24 := by
    rw [show (0 : Fin 6) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 5) = 1 from rfl, htail1, diabetesRawPerm_apply, diabetesWeight_def]
    norm_num
  have hstep0 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 0 =
      288 / 10000 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hstep1 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 1 =
      209 / 6000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hstep2 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 2 =
      585 / 10000 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hstep3 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 3 =
      207 / 6000 := by
    rw [stepProduct_apply, htail3, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hstep4 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 4 =
      63 / 1000 := by
    rw [stepProduct_apply, htail4, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hstep5 : stepProduct diabetesWeight diabetesPValue diabetesRawPerm 5 =
      88 / 1000 := by
    rw [stepProduct_apply, htail5, weightedPValue_apply, diabetesRawPerm_apply, diabetesWeight_def,
      diabetesPValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 0 = 288 / 10000 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 1 = 209 / 6000 := by
    rw [show (1 : Fin 6) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 5) = 1 from rfl, show Fin.castSucc (0 : Fin 5) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 2 = 585 / 10000 := by
    rw [show (2 : Fin 6) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 5) = 2 from rfl, show Fin.castSucc (1 : Fin 5) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  have hadj3 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 3 = 585 / 10000 := by
    rw [show (3 : Fin 6) = Fin.succ 2 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (2 : Fin 5) = 3 from rfl, show Fin.castSucc (2 : Fin 5) = 2 from rfl,
      hstep3, hadj2]
    norm_num
  have hadj4 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 4 = 63 / 1000 := by
    rw [show (4 : Fin 6) = Fin.succ 3 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (3 : Fin 5) = 4 from rfl, show Fin.castSucc (3 : Fin 5) = 3 from rfl,
      hstep4, hadj3]
    norm_num
  have hadj5 : orderedAdjustedPValueWithPerm diabetesWeight diabetesPValue
      diabetesRawPerm 5 = 88 / 1000 := by
    rw [show (5 : Fin 6) = Fin.succ 4 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (4 : Fin 5) = 5 from rfl, show Fin.castSucc (4 : Fin 5) = 4 from rfl,
      hstep5, hadj4]
    norm_num
  ext i
  rw [wapAdjustedPValue_apply, adjustedPValueWithPerm_apply, rawSort_diabetes,
    diabetesRawPerm_symm_apply]
  fin_cases i
  · exact hadj1
  · exact hadj3
  · exact hadj0
  · exact hadj2
  · exact hadj4
  · exact hadj5

/-- In the Type 2 diabetes trial at $\alpha = 0.05$, WHP rejects $H_1, H_2, H_3, H_4$
(`{0, 1, 2, 3}`), whereas WAP rejects only $H_1$ and $H_3$ (`{0, 2}`). -/
theorem rejectSets_diabetes :
    whpRejectSet diabetesWeight (5 / 100) diabetesPValue = {0, 1, 2, 3} ∧
    wapRejectSet diabetesWeight (5 / 100) diabetesPValue = {0, 2} := by
  have hα : (5 / 100 : ℝ) < 1 := by norm_num
  constructor
  · ext i
    rw [← whpAdjustedPValue_le_iff_mem_whpRejectSet diabetesWeight_pos i hα,
      whpAdjustedPValue_diabetes]
    fin_cases i <;> simp <;> norm_num
  · ext i
    rw [← wapAdjustedPValue_le_iff_mem_wapRejectSet diabetesWeight_pos i hα,
      wapAdjustedPValue_diabetes]
    fin_cases i <;> simp <;> norm_num

end Papers.arxiv_2604_20016
