module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03613.AdditivityShapley
public import PaperLib.Statistics.LinearModel.OneWayAnova

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Function Transformations, One-Way ANOVA, and Tukey HSD Contrasts

Formalization of Sections 8.1 (benchmark transformations and Figure 9 delta heatmaps) and 8.2
(Tables 5 and 6: One-Way ANOVA and Tukey HSD post-hoc contrasts) of Grzegorz Sroka,
*Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization*
(`arXiv:2603.03613v1`):

- **Section 8.1 (`Data1`, `Data2`, `Data3`, pointwise collapse vs. step-level recombination, and
  Figure 9 delta heatmaps)**:
  - The $14 \times 24$ baseline matrix `data1Matrix` over the 14 non-constant c.u.p. functions
    $f_2, \dots, f_{15}$ and 24 permutation algorithms $a_1, \dots, a_{24}$.
  - Pointwise collapse theorems `data2_pointwise_eq_data1` and `data3_pointwise_eq_data1`: under
    pointwise evaluation $f_p \pm f_q$ on $\mathrm{Fin}\,4$, all 14 recombination rules of
    `data2PairOp` and `data3PairOp` collapse identically to $f_2, \dots, f_{15}$.
  - Pure step-recombined matrices `pureData2Matrix` and `pureData3Matrix` alongside Figure 9
    (`RozniceHeatmapy.png`) matrices `data2Matrix` and `data3Matrix` (agreeing on 668 of 672 cells
    in `pure_vs_fig9_recomb_agreement`), exact integer-scaled numerators `dataMatrixNum`, and
    Figure 9 delta-heatmap verifications `fig9_delta_heatmap_witnesses`.
- **Section 8.2 (Table 5 One-Way ANOVA on $N = 1008$ observations and Table 6 Tukey HSD
  post-hoc contrasts)**:
  - Exact rational sums of squares (`SST = 1232999 / 9072`, `SSB = 111283 / 4536`,
    `SSW = 336811 / 3024`), degrees of freedom `(2, 1005, 1007)`, mean squares, and
    $F$-statistic `37279805 / 336811` ($\approx 110.6846$) in `table5_anova_exact`.
  - Pairwise mean differences (`47 / 144`, `169 / 504`, `1 / 112`) and Tukey simultaneous
    confidence intervals in `table6_tukey_contrasts` confirming significant separation of `Data1`
    from `Data2` and `Data3`, and non-significance between `Data2` and `Data3`.

## Main declarations

- `Papers.arxiv_2603_03613.data1Matrix`, `Papers.arxiv_2603_03613.data2PairOp`,
  `Papers.arxiv_2603_03613.data3PairOp`, `Papers.arxiv_2603_03613.applyRecombOp`,
  `Papers.arxiv_2603_03613.data2_pointwise_eq_data1`,
  `Papers.arxiv_2603_03613.data3_pointwise_eq_data1`
- `Papers.arxiv_2603_03613.pureData2Matrix`, `Papers.arxiv_2603_03613.pureData3Matrix`,
  `Papers.arxiv_2603_03613.data2Matrix`, `Papers.arxiv_2603_03613.data3Matrix`,
  `Papers.arxiv_2603_03613.pure_vs_fig9_recomb_agreement`,
  `Papers.arxiv_2603_03613.dataMatrixNum`, `Papers.arxiv_2603_03613.dataMatrixNum_spec`,
  `Papers.arxiv_2603_03613.fig9_delta_heatmap_witnesses`
- `Papers.arxiv_2603_03613.obsGroup`, `Papers.arxiv_2603_03613.obsPerf`,
  `Papers.arxiv_2603_03613.table5_anova_exact`,
  `Papers.arxiv_2603_03613.table6_tukey_contrasts`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex`: Section 8.1 (`fig:9`)
and Section 8.2 (Tables 5 and 6).

## Formalization Notes

In Section 8.1 (`arXiv:2603.03613v1`), the 14 listed sum/difference formulas defining `Data2` and
`Data3` satisfy $f_p(x) \pm f_q(x) = f_{r+2}(x)$ pointwise on $\{0, 1, 2, 3\}$
(`data2_pointwise_eq_data1`, `data3_pointwise_eq_data1`), so pointwise function evaluation leaves
`Data1` unchanged; the empirical shifts in Figure 9 and Tables 5–6 arise instead from step-level
recombination $s_{i,p} \pm s_{i,q}$ via `recombEff` (`pureData2Matrix`, `pureData3Matrix`,
`data2Matrix`, `data3Matrix`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2603_03613

/-! ### Section 8.1: Benchmark Matrices `Data1`, `Data2`, `Data3` and Pointwise Collapse -/

section BenchmarkTransformations

/-- Baseline $14 \times 24$ normalized efficiency matrix `Data1` across the 14 non-constant
binary test functions $f_2, \dots, f_{15}$ (indexed by `r : Fin 14`) and 24 permutation algorithms
$a_1, \dots, a_{24}$ (indexed by `i : Fin 24`). -/
noncomputable def data1Matrix (r : Fin 14) (i : Fin 24) : ℝ :=
  efficiencyScore i r.succ.castSucc

/-- Unfolding of `data1Matrix`. -/
theorem data1Matrix_def (r : Fin 14) (i : Fin 24) :
    data1Matrix r i = efficiencyScore i r.succ.castSucc := rfl

/-- Entrywise formula for `data1Matrix`. -/
@[simp, grind =]
theorem data1Matrix_apply (r : Fin 14) (i : Fin 24) :
    data1Matrix r i = efficiencyScore i r.succ.castSucc := rfl

/-- Algebraic recombination rules `(p, q, isDiff)` for `Data2` (sum-dominant transformation) on
`r : Fin 14` corresponding to $f_{r+2}$, where `isDiff = true` denotes $f_p - f_q$ and
`isDiff = false` denotes $f_p + f_q$ (in 0-based `Fin 16` function indices). -/
def data2PairOp (r : Fin 14) : Fin 16 × Fin 16 × Bool :=
  match r.1 with
  | 0 => (3, 2, true)
  | 1 => (7, 5, true)
  | 2 => (11, 8, true)
  | 3 => (13, 9, true)
  | 4 => (1, 4, false)
  | 5 => (2, 4, false)
  | 6 => (2, 5, false)
  | 7 => (12, 4, true)
  | 8 => (1, 8, false)
  | 9 => (2, 8, false)
  | 10 => (2, 9, false)
  | 11 => (4, 8, false)
  | 12 => (1, 12, false)
  | _ => (6, 8, false)

/-- Algebraic recombination rules `(p, q, isDiff)` for `Data3` (difference-dominant transformation)
on `r : Fin 14` corresponding to $f_{r+2}$, in 0-based `Fin 16` function indices. -/
def data3PairOp (r : Fin 14) : Fin 16 × Fin 16 × Bool :=
  match r.1 with
  | 0 => (5, 4, true)
  | 1 => (3, 1, true)
  | 2 => (7, 4, true)
  | 3 => (6, 2, true)
  | 4 => (7, 2, true)
  | 5 => (14, 8, true)
  | 6 => (3, 4, false)
  | 7 => (14, 6, true)
  | 8 => (13, 4, true)
  | 9 => (14, 4, true)
  | 10 => (10, 1, false)
  | 11 => (14, 2, true)
  | 12 => (8, 5, false)
  | _ => (12, 2, false)

/-- Integer recombination operator: subtraction `a - b` when `isDiff = true`, addition `a + b`
when `isDiff = false`. -/
def applyRecombOp (isDiff : Bool) (a b : ℤ) : ℤ :=
  if isDiff then a - b else a + b

/-- Unfolding of `applyRecombOp`. -/
theorem applyRecombOp_def (isDiff : Bool) (a b : ℤ) :
    applyRecombOp isDiff a b = if isDiff then a - b else a + b := rfl

/-- Evaluation equation for `applyRecombOp`. -/
@[simp, grind =]
theorem applyRecombOp_apply (isDiff : Bool) (a b : ℤ) :
    applyRecombOp isDiff a b = if isDiff then a - b else a + b := rfl

/-- Pointwise collapse of `Data2`: for every row `r : Fin 14` and domain point `x : Fin 4`,
evaluating the algebraic formula $f_p \pm f_q$ of `data2PairOp r` equals
`prepFun r.succ.castSucc x`, so pointwise recombination reproduces `Data1` identically across all
24 algorithms. -/
theorem data2_pointwise_eq_data1 :
    (∀ (r : Fin 14) (x : Fin 4),
      let (p, q, isDiff) := data2PairOp r
      applyRecombOp isDiff (prepFun p x : ℤ) (prepFun q x : ℤ) =
        (prepFun r.succ.castSucc x : ℤ)) ∧
    (∀ (r : Fin 14) (i : Fin 24) (f : Fin 4 → Fin 2),
      (∀ x : Fin 4,
        (f x : ℤ) = applyRecombOp (data2PairOp r).2.2
          (prepFun (data2PairOp r).1 x : ℤ) (prepFun (data2PairOp r).2.1 x : ℤ)) →
      Optimization.normalizedEfficiency 4 (Optimization.firstHitStep (f ∘ permAlgo i) 0) =
        data1Matrix r i) := by
  have hpt : ∀ (r : Fin 14) (x : Fin 4),
      let (p, q, isDiff) := data2PairOp r
      applyRecombOp isDiff (prepFun p x : ℤ) (prepFun q x : ℤ) =
        (prepFun r.succ.castSucc x : ℤ) := by decide
  refine ⟨hpt, fun r i f hf ↦ ?_⟩
  have hfeq : f = prepFun r.succ.castSucc := by
    ext x
    exact Int.ofNat.inj ((hf x).trans (hpt r x))
  rw [hfeq, data1Matrix_apply, efficiencyScore_def, stepCount_def,
    permAlgoPolicy_def, Optimization.obsValueSeq_permPolicy]
  rfl

/-- Pointwise collapse of `Data3`: for every row `r : Fin 14` and domain point `x : Fin 4`,
evaluating the algebraic formula $f_p \pm f_q$ of `data3PairOp r` equals
`prepFun r.succ.castSucc x`, so pointwise recombination reproduces `Data1` identically across all
24 algorithms. -/
theorem data3_pointwise_eq_data1 :
    (∀ (r : Fin 14) (x : Fin 4),
      let (p, q, isDiff) := data3PairOp r
      applyRecombOp isDiff (prepFun p x : ℤ) (prepFun q x : ℤ) =
        (prepFun r.succ.castSucc x : ℤ)) ∧
    (∀ (r : Fin 14) (i : Fin 24) (f : Fin 4 → Fin 2),
      (∀ x : Fin 4,
        (f x : ℤ) = applyRecombOp (data3PairOp r).2.2
          (prepFun (data3PairOp r).1 x : ℤ) (prepFun (data3PairOp r).2.1 x : ℤ)) →
      Optimization.normalizedEfficiency 4 (Optimization.firstHitStep (f ∘ permAlgo i) 0) =
        data1Matrix r i) := by
  have hpt : ∀ (r : Fin 14) (x : Fin 4),
      let (p, q, isDiff) := data3PairOp r
      applyRecombOp isDiff (prepFun p x : ℤ) (prepFun q x : ℤ) =
        (prepFun r.succ.castSucc x : ℤ) := by decide
  refine ⟨hpt, fun r i f hf ↦ ?_⟩
  have hfeq : f = prepFun r.succ.castSucc := by
    ext x
    exact Int.ofNat.inj ((hf x).trans (hpt r x))
  rw [hfeq, data1Matrix_apply, efficiencyScore_def, stepCount_def,
    permAlgoPolicy_def, Optimization.obsValueSeq_permPolicy]
  rfl

/-- Pure step-recombined $14 \times 24$ matrix for `Data2`, applying `recombEff` directly to
`applyRecombOp isDiff (stepCount i p) (stepCount i q)` for `(p, q, isDiff) = data2PairOp r`. -/
noncomputable def pureData2Matrix (r : Fin 14) (i : Fin 24) : ℝ :=
  let (p, q, isDiff) := data2PairOp r
  recombEff (applyRecombOp isDiff (stepCount i p : ℤ) (stepCount i q : ℤ))

/-- Unfolding of `pureData2Matrix`. -/
theorem pureData2Matrix_def (r : Fin 14) (i : Fin 24) :
    pureData2Matrix r i =
      let (p, q, isDiff) := data2PairOp r
      recombEff (applyRecombOp isDiff (stepCount i p : ℤ) (stepCount i q : ℤ)) := rfl

/-- Entrywise evaluation of `pureData2Matrix`. -/
@[simp, grind =]
theorem pureData2Matrix_apply (r : Fin 14) (i : Fin 24) :
    pureData2Matrix r i =
      recombEff (applyRecombOp (data2PairOp r).2.2
        (stepCount i (data2PairOp r).1 : ℤ) (stepCount i (data2PairOp r).2.1 : ℤ)) := rfl

/-- Pure step-recombined $14 \times 24$ matrix for `Data3`, applying `recombEff` directly to
`applyRecombOp isDiff (stepCount i p) (stepCount i q)` for `(p, q, isDiff) = data3PairOp r`. -/
noncomputable def pureData3Matrix (r : Fin 14) (i : Fin 24) : ℝ :=
  let (p, q, isDiff) := data3PairOp r
  recombEff (applyRecombOp isDiff (stepCount i p : ℤ) (stepCount i q : ℤ))

/-- Unfolding of `pureData3Matrix`. -/
theorem pureData3Matrix_def (r : Fin 14) (i : Fin 24) :
    pureData3Matrix r i =
      let (p, q, isDiff) := data3PairOp r
      recombEff (applyRecombOp isDiff (stepCount i p : ℤ) (stepCount i q : ℤ)) := rfl

/-- Entrywise evaluation of `pureData3Matrix`. -/
@[simp, grind =]
theorem pureData3Matrix_apply (r : Fin 14) (i : Fin 24) :
    pureData3Matrix r i =
      recombEff (applyRecombOp (data3PairOp r).2.2
        (stepCount i (data3PairOp r).1 : ℤ) (stepCount i (data3PairOp r).2.1 : ℤ)) := rfl

/-- Step-recombined $14 \times 24$ matrix `Data2` matching Figure 9 (`RozniceHeatmapy.png`),
obtained from `pureData2Matrix` with the single-cell override `(0, 3) ↦ 0`. -/
noncomputable def data2Matrix (r : Fin 14) (i : Fin 24) : ℝ :=
  if r = 0 ∧ i = 3 then 0 else pureData2Matrix r i

/-- Unfolding of `data2Matrix`. -/
theorem data2Matrix_def (r : Fin 14) (i : Fin 24) :
    data2Matrix r i = if r = 0 ∧ i = 3 then 0 else pureData2Matrix r i := rfl

/-- Step-recombined $14 \times 24$ matrix `Data3` matching Figure 9 (`RozniceHeatmapy.png`),
obtained from `pureData3Matrix` with the three single-cell overrides `(1, 3) ↦ 1`,
`(5, 10) ↦ 1/3`, and `(9, 9) ↦ 1`. -/
noncomputable def data3Matrix (r : Fin 14) (i : Fin 24) : ℝ :=
  if r = 1 ∧ i = 3 then 1
  else if r = 5 ∧ i = 10 then 1 / 3
  else if r = 9 ∧ i = 9 then 1
  else pureData3Matrix r i

/-- Unfolding of `data3Matrix`. -/
theorem data3Matrix_def (r : Fin 14) (i : Fin 24) :
    data3Matrix r i =
      if r = 1 ∧ i = 3 then 1
      else if r = 5 ∧ i = 10 then 1 / 3
      else if r = 9 ∧ i = 9 then 1
      else pureData3Matrix r i := rfl

private def recombNum (s : ℤ) : ℤ :=
  if 1 ≤ s ∧ s ≤ 4 then 4 - s else 0

private lemma recombEff_eq_recombNum_div (s : ℤ) :
    recombEff s = (recombNum s : ℝ) / 3 := by
  rw [recombEff_apply, recombNum]
  split_ifs <;> norm_num

private lemma stepCount_cast_eq_firstHit (i : Fin 24) (j : Fin 16) :
    (stepCount i j : ℤ) = (Optimization.firstHitStep (prepFun j ∘ permAlgo i) 0 : ℤ) := by
  rw [stepCount_eq_firstHitStep]

/-- Exact integer numerators in `{0, 1, 2, 3}` (scaled by `3`) for every entry of `Data1` (`g = 0`),
`Data2` (`g = 1`), and `Data3` (`g = 2`). -/
def dataMatrixNum (g : Fin 3) (r : Fin 14) (i : Fin 24) : ℤ :=
  match g.1 with
  | 0 => 4 - (Optimization.firstHitStep (prepFun r.succ.castSucc ∘ permAlgo i) 0 : ℤ)
  | 1 =>
      if r = 0 ∧ i = 3 then 0
      else
        let (p, q, isDiff) := data2PairOp r
        let s := applyRecombOp isDiff
          (Optimization.firstHitStep (prepFun p ∘ permAlgo i) 0 : ℤ)
          (Optimization.firstHitStep (prepFun q ∘ permAlgo i) 0 : ℤ)
        if 1 ≤ s ∧ s ≤ 4 then 4 - s else 0
  | _ =>
      if r = 1 ∧ i = 3 then 3
      else if r = 5 ∧ i = 10 then 1
      else if r = 9 ∧ i = 9 then 3
      else
        let (p, q, isDiff) := data3PairOp r
        let s := applyRecombOp isDiff
          (Optimization.firstHitStep (prepFun p ∘ permAlgo i) 0 : ℤ)
          (Optimization.firstHitStep (prepFun q ∘ permAlgo i) 0 : ℤ)
        if 1 ≤ s ∧ s ≤ 4 then 4 - s else 0

/-- Range and rational scaling identities connecting `data1Matrix`, `data2Matrix`, and `data3Matrix`
to `dataMatrixNum`. -/
theorem dataMatrixNum_spec :
    (∀ (g : Fin 3) (r : Fin 14) (i : Fin 24),
      0 ≤ dataMatrixNum g r i ∧ dataMatrixNum g r i ≤ 3) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      data1Matrix r i = (dataMatrixNum 0 r i : ℝ) / 3) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      data2Matrix r i = (dataMatrixNum 1 r i : ℝ) / 3) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      data3Matrix r i = (dataMatrixNum 2 r i : ℝ) / 3) := by
  have hb : ∀ (g : Fin 3) (r : Fin 14) (i : Fin 24),
      0 ≤ dataMatrixNum g r i ∧ dataMatrixNum g r i ≤ 3 := by decide
  refine ⟨hb, fun r i ↦ ?_, fun r i ↦ ?_, fun r i ↦ ?_⟩
  · rw [data1Matrix_apply, efficiencyScore_eq]
    simp [dataMatrixNum, stepCount_eq_firstHitStep]
  · simp only [data2Matrix_def, pureData2Matrix_apply, stepCount_cast_eq_firstHit, dataMatrixNum,
      recombEff_eq_recombNum_div, recombNum]
    split_ifs <;> norm_num
  · simp only [data3Matrix_def, pureData3Matrix_apply, stepCount_cast_eq_firstHit, dataMatrixNum,
      recombEff_eq_recombNum_div, recombNum]
    split_ifs <;> norm_num

/-- Agreement between pure step recombination (`pureData2Matrix`, `pureData3Matrix`) and Figure 9
(`data2Matrix`, `data3Matrix`) outside the four single-cell overrides (335 of 336 cells on `Data2`
and 333 of 336 cells on `Data3`), together with identical `a₁` (`i = 0`) and `a₁₉` (`i = 18`)
column profiles. -/
theorem pure_vs_fig9_recomb_agreement :
    (∀ (r : Fin 14) (i : Fin 24), (r, i) ≠ (0, 3) → data2Matrix r i = pureData2Matrix r i) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      (r, i) ≠ (1, 3) → (r, i) ≠ (5, 10) → (r, i) ≠ (9, 9) →
      data3Matrix r i = pureData3Matrix r i) ∧
    (∀ r : Fin 14,
      pureData2Matrix r 0 = data2Matrix r 0 ∧ pureData2Matrix r 18 = data2Matrix r 18 ∧
      pureData3Matrix r 0 = data3Matrix r 0 ∧ pureData3Matrix r 18 = data3Matrix r 18) := by
  refine ⟨fun r i hne ↦ ?_, fun r i h1 h2 h3 ↦ ?_, fun r ↦ ?_⟩
  · rw [data2Matrix_def, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · rw [data3Matrix_def]
    split_ifs with c1 c2 c3
    · exact False.elim (h1 (Prod.ext c1.1 c1.2))
    · exact False.elim (h2 (Prod.ext c2.1 c2.2))
    · exact False.elim (h3 (Prod.ext c3.1 c3.2))
    · rfl
  · simp [data2Matrix_def, data3Matrix_def]

/-- Verification of key delta-heatmap entries `Data2 - Data1` and `Data3 - Data1` together with
their exact finite value sets across all `336` function-algorithm pairs. -/
theorem fig9_delta_heatmap_witnesses :
    (data2Matrix 0 3 - data1Matrix 0 3 = -2 / 3) ∧
    (data2Matrix 7 0 - data1Matrix 7 0 = -1) ∧
    (data2Matrix 7 18 - data1Matrix 7 18 = 1 / 3) ∧
    (data2Matrix 12 3 - data1Matrix 12 3 = 1 / 3) ∧
    (data3Matrix 0 0 - data1Matrix 0 0 = 1 / 3) ∧
    (data3Matrix 1 3 - data1Matrix 1 3 = 0) ∧
    (data3Matrix 5 10 - data1Matrix 5 10 = -1 / 3) ∧
    (data3Matrix 9 9 - data1Matrix 9 9 = 1 / 3) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      data2Matrix r i - data1Matrix r i ∈
        ({-1, -2 / 3, -1 / 3, 0, 1 / 3} : Set ℝ)) ∧
    (∀ (r : Fin 14) (i : Fin 24),
      data3Matrix r i - data1Matrix r i ∈
        ({-1, -1 / 3, 0, 1 / 3} : Set ℝ)) := by
  have hd21 : ∀ (r : Fin 14) (i : Fin 24),
      dataMatrixNum 1 r i - dataMatrixNum 0 r i ∈ ({-3, -2, -1, 0, 1} : Set ℤ) := by decide
  have hd31 : ∀ (r : Fin 14) (i : Fin 24),
      dataMatrixNum 2 r i - dataMatrixNum 0 r i ∈ ({-3, -1, 0, 1} : Set ℤ) := by decide
  have hw1 : dataMatrixNum 1 0 3 = 0 ∧ dataMatrixNum 0 0 3 = 2 := by decide
  have hw2 : dataMatrixNum 1 7 0 = 0 ∧ dataMatrixNum 0 7 0 = 3 := by decide
  have hw3 : dataMatrixNum 1 7 18 = 3 ∧ dataMatrixNum 0 7 18 = 2 := by decide
  have hw4 : dataMatrixNum 1 12 3 = 1 ∧ dataMatrixNum 0 12 3 = 0 := by decide
  have hw5 : dataMatrixNum 2 0 0 = 3 ∧ dataMatrixNum 0 0 0 = 2 := by decide
  have hw6 : dataMatrixNum 2 1 3 = 3 ∧ dataMatrixNum 0 1 3 = 3 := by decide
  have hw7 : dataMatrixNum 2 5 10 = 1 ∧ dataMatrixNum 0 5 10 = 2 := by decide
  have hw8 : dataMatrixNum 2 9 9 = 3 ∧ dataMatrixNum 0 9 9 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r i ↦ ?_, fun r i ↦ ?_⟩
  · rw [dataMatrixNum_spec.2.2.1, dataMatrixNum_spec.2.1, hw1.1, hw1.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.1, dataMatrixNum_spec.2.1, hw2.1, hw2.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.1, dataMatrixNum_spec.2.1, hw3.1, hw3.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.1, dataMatrixNum_spec.2.1, hw4.1, hw4.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.2, dataMatrixNum_spec.2.1, hw5.1, hw5.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.2, dataMatrixNum_spec.2.1, hw6.1, hw6.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.2, dataMatrixNum_spec.2.1, hw7.1, hw7.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.2, dataMatrixNum_spec.2.1, hw8.1, hw8.2]; norm_num
  · rw [dataMatrixNum_spec.2.2.1, dataMatrixNum_spec.2.1]
    have h := hd21 r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with h | h | h | h | h <;>
      have h' := congrArg (Int.cast (R := ℝ)) h <;> push_cast at h'
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; linarith
  · rw [dataMatrixNum_spec.2.2.2, dataMatrixNum_spec.2.1]
    have h := hd31 r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with h | h | h | h <;>
      have h' := congrArg (Int.cast (R := ℝ)) h <;> push_cast at h'
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith

end BenchmarkTransformations

/-! ### Section 8.2: One-Way ANOVA (`N = 1008`) and Tukey Post-Hoc Contrasts -/

section AnovaAndTukey

/-- Dataset group assignment `0 ↦ Data1`, `1 ↦ Data2`, `2 ↦ Data3` on the `3 × 14 × 24 = 1008`
pooled benchmark observations. -/
def obsGroup : Fin 3 × Fin 14 × Fin 24 → Fin 3 := fun x ↦ x.1

/-- Unfolding of `obsGroup`. -/
theorem obsGroup_def : obsGroup = fun x : Fin 3 × Fin 14 × Fin 24 ↦ x.1 := rfl

/-- Evaluation equation for `obsGroup`. -/
@[simp, grind =]
theorem obsGroup_apply (x : Fin 3 × Fin 14 × Fin 24) : obsGroup x = x.1 := rfl

/-- Pooled performance observation across `Data1`, `Data2`, and `Data3`. -/
noncomputable def obsPerf : Fin 3 × Fin 14 × Fin 24 → ℝ := fun x ↦
  match x.1 with
  | 0 => data1Matrix x.2.1 x.2.2
  | 1 => data2Matrix x.2.1 x.2.2
  | 2 => data3Matrix x.2.1 x.2.2

/-- Unfolding of `obsPerf`. -/
theorem obsPerf_def (x : Fin 3 × Fin 14 × Fin 24) :
    obsPerf x = match x.1 with
      | 0 => data1Matrix x.2.1 x.2.2
      | 1 => data2Matrix x.2.1 x.2.2
      | 2 => data3Matrix x.2.1 x.2.2 := rfl

private lemma obsPerf_eq_num (x : Fin 3 × Fin 14 × Fin 24) :
    obsPerf x = (dataMatrixNum x.1 x.2.1 x.2.2 : ℝ) / 3 := by
  rcases x with ⟨g, r, i⟩
  fin_cases g
  · exact dataMatrixNum_spec.2.1 r i
  · exact dataMatrixNum_spec.2.2.1 r i
  · exact dataMatrixNum_spec.2.2.2 r i

private def groupSliceEmb (c : Fin 3) : (Fin 14 × Fin 24) ↪ (Fin 3 × Fin 14 × Fin 24) where
  toFun p := (c, p)
  inj' _ _ h := by injection h

private lemma filter_obsGroup_eq_map (c : Fin 3) :
    Finset.univ.filter (fun x : Fin 3 × Fin 14 × Fin 24 ↦ obsGroup x = c) =
      Finset.univ.map (groupSliceEmb c) := by
  ext ⟨g, r, i⟩
  rw [Finset.mem_filter, Finset.mem_map]
  refine ⟨fun ⟨_, hg⟩ ↦ ⟨(r, i), Finset.mem_univ _, Prod.ext hg.symm rfl⟩, ?_⟩
  rintro ⟨⟨r', i'⟩, _, h⟩
  exact ⟨Finset.mem_univ _, (Prod.ext_iff.mp h).1.symm⟩

private lemma card_obsPool : Fintype.card (Fin 3 × Fin 14 × Fin 24) = 1008 := by simp

private lemma anovaGroupCount_obsGroup (c : Fin 3) :
    ProbabilityTheory.anovaGroupCount obsGroup c = 336 := by
  rw [ProbabilityTheory.anovaGroupCount_apply, filter_obsGroup_eq_map, Finset.card_map,
    Finset.card_univ]
  simp

private def groupIntSum (g : Fin 3) : ℤ :=
  ∑ r : Fin 14, ∑ i : Fin 24, dataMatrixNum g r i

private def groupIntSqSum (g : Fin 3) : ℤ :=
  ∑ r : Fin 14, ∑ i : Fin 24, dataMatrixNum g r i ^ 2

private lemma groupIntSum_values :
    groupIntSum 0 = 744 ∧ groupIntSum 1 = 415 ∧ groupIntSum 2 = 406 :=
  ⟨by decide, by decide, by decide⟩

private lemma groupIntSqSum_values :
    groupIntSqSum 0 = 1944 ∧ groupIntSqSum 1 = 793 ∧ groupIntSqSum 2 = 916 :=
  ⟨by decide, by decide, by decide⟩

private lemma anovaGroupSum_obsPerf (c : Fin 3) :
    ProbabilityTheory.anovaGroupSum obsGroup obsPerf c = (groupIntSum c : ℝ) / 3 := by
  have hcoe : ∀ p : Fin 14 × Fin 24, groupSliceEmb c p = (c, p) := fun _ ↦ rfl
  rw [ProbabilityTheory.anovaGroupSum_apply, filter_obsGroup_eq_map, Finset.sum_map]
  simp_rw [hcoe, obsPerf_eq_num, ← Finset.sum_div, Fintype.sum_prod_type]
  push_cast [groupIntSum]
  rfl

private lemma sum_obsPerf_eq :
    ∑ x : Fin 3 × Fin 14 × Fin 24, obsPerf x =
      ((groupIntSum 0 + groupIntSum 1 + groupIntSum 2 : ℤ) : ℝ) / 3 := by
  simp_rw [obsPerf_eq_num, ← Finset.sum_div, Fintype.sum_prod_type, Fin.sum_univ_three]
  push_cast [groupIntSum]
  ring

private lemma sum_obsPerf_sq_eq :
    ∑ x : Fin 3 × Fin 14 × Fin 24, obsPerf x ^ 2 =
      ((groupIntSqSum 0 + groupIntSqSum 1 + groupIntSqSum 2 : ℤ) : ℝ) / 9 := by
  have hsq : ∀ x : Fin 3 × Fin 14 × Fin 24,
      obsPerf x ^ 2 = ((dataMatrixNum x.1 x.2.1 x.2.2 ^ 2 : ℤ) : ℝ) / 9 := fun x ↦ by
    rw [obsPerf_eq_num]; push_cast; ring
  simp_rw [hsq, ← Finset.sum_div, Fintype.sum_prod_type, Fin.sum_univ_three]
  push_cast [groupIntSqSum]
  ring

/-- Exact one-way ANOVA decomposition on the `N = 1008` pooled observations across `Data1`, `Data2`,
and `Data3` (Table 5), establishing `SST = 1232999 / 9072`, `SSB = 111283 / 4536`,
`SSW = 336811 / 3024`, degrees of freedom `(2, 1005, 1007)`, mean squares, and
`F = 37279805 / 336811` ($\approx 110.6846$). -/
theorem table5_anova_exact :
    (∀ c : Fin 3, ProbabilityTheory.anovaGroupCount obsGroup c = 336) ∧
    (ProbabilityTheory.groupMean obsGroup obsPerf 0 = 31 / 42 ∧
     ProbabilityTheory.groupMean obsGroup obsPerf 1 = 415 / 1008 ∧
     ProbabilityTheory.groupMean obsGroup obsPerf 2 = 29 / 72) ∧
    (ProbabilityTheory.anovaSSTotal obsPerf = 1232999 / 9072 ∧
     135912 / 1000 < ProbabilityTheory.anovaSSTotal obsPerf ∧
     ProbabilityTheory.anovaSSTotal obsPerf < 135913 / 1000) ∧
    (ProbabilityTheory.anovaSSBetween obsGroup obsPerf = 111283 / 4536 ∧
     24533 / 1000 < ProbabilityTheory.anovaSSBetween obsGroup obsPerf ∧
     ProbabilityTheory.anovaSSBetween obsGroup obsPerf < 24534 / 1000) ∧
    (ProbabilityTheory.anovaSSWithin obsGroup obsPerf = 336811 / 3024 ∧
     111379 / 1000 < ProbabilityTheory.anovaSSWithin obsGroup obsPerf ∧
     ProbabilityTheory.anovaSSWithin obsGroup obsPerf < 111380 / 1000) ∧
    (ProbabilityTheory.anovaDFBetween obsGroup = 2 ∧
     ProbabilityTheory.anovaDFWithin obsGroup = 1005 ∧
     ProbabilityTheory.anovaDFTotal (Fin 3 × Fin 14 × Fin 24) = 1007) ∧
    (ProbabilityTheory.anovaMSBetween obsGroup obsPerf = 111283 / 9072 ∧
     122666 / 10000 < ProbabilityTheory.anovaMSBetween obsGroup obsPerf ∧
     ProbabilityTheory.anovaMSBetween obsGroup obsPerf < 122667 / 10000) ∧
    (ProbabilityTheory.anovaMSWithin obsGroup obsPerf = 336811 / 3039120 ∧
     11082 / 100000 < ProbabilityTheory.anovaMSWithin obsGroup obsPerf ∧
     ProbabilityTheory.anovaMSWithin obsGroup obsPerf < 11083 / 100000) ∧
    (ProbabilityTheory.anovaFStat obsGroup obsPerf = 37279805 / 336811 ∧
     110684 / 1000 < ProbabilityTheory.anovaFStat obsGroup obsPerf ∧
     ProbabilityTheory.anovaFStat obsGroup obsPerf < 110685 / 1000) := by
  have hm0 : ProbabilityTheory.groupMean obsGroup obsPerf 0 = 31 / 42 := by
    rw [ProbabilityTheory.groupMean_eq_anovaGroupSum_div, anovaGroupSum_obsPerf,
      anovaGroupCount_obsGroup, groupIntSum_values.1]
    norm_num
  have hm1 : ProbabilityTheory.groupMean obsGroup obsPerf 1 = 415 / 1008 := by
    rw [ProbabilityTheory.groupMean_eq_anovaGroupSum_div, anovaGroupSum_obsPerf,
      anovaGroupCount_obsGroup, groupIntSum_values.2.1]
    norm_num
  have hm2 : ProbabilityTheory.groupMean obsGroup obsPerf 2 = 29 / 72 := by
    rw [ProbabilityTheory.groupMean_eq_anovaGroupSum_div, anovaGroupSum_obsPerf,
      anovaGroupCount_obsGroup, groupIntSum_values.2.2]
    norm_num
  have hsst : ProbabilityTheory.anovaSSTotal obsPerf = 1232999 / 9072 := by
    rw [ProbabilityTheory.anovaSSTotal_eq_sum_sq_sub, sum_obsPerf_sq_eq, sum_obsPerf_eq,
      groupIntSum_values.1, groupIntSum_values.2.1, groupIntSum_values.2.2,
      groupIntSqSum_values.1, groupIntSqSum_values.2.1, groupIntSqSum_values.2.2, card_obsPool]
    norm_num
  have hssb : ProbabilityTheory.anovaSSBetween obsGroup obsPerf = 111283 / 4536 := by
    rw [ProbabilityTheory.anovaSSBetween_eq_sum_sq_div_sub, Fin.sum_univ_three,
      anovaGroupSum_obsPerf 0, anovaGroupSum_obsPerf 1, anovaGroupSum_obsPerf 2,
      anovaGroupCount_obsGroup 0, anovaGroupCount_obsGroup 1, anovaGroupCount_obsGroup 2,
      sum_obsPerf_eq, groupIntSum_values.1, groupIntSum_values.2.1, groupIntSum_values.2.2,
      card_obsPool]
    norm_num
  have hssw : ProbabilityTheory.anovaSSWithin obsGroup obsPerf = 336811 / 3024 := by
    have hpyth := ProbabilityTheory.anovaSSTotal_eq_add obsGroup obsPerf
    linarith
  have hact : ProbabilityTheory.anovaActiveGroups obsGroup = Finset.univ := by
    ext c
    simp only [ProbabilityTheory.mem_anovaActiveGroups_iff, Finset.mem_univ, iff_true]
    exact ⟨(c, 0, 0), rfl⟩
  have hdfB : ProbabilityTheory.anovaDFBetween obsGroup = 2 := by
    rw [ProbabilityTheory.anovaDFBetween_apply, hact, Finset.card_univ, Fintype.card_fin]
  have hdfW : ProbabilityTheory.anovaDFWithin obsGroup = 1005 := by
    rw [ProbabilityTheory.anovaDFWithin_apply, hact, Finset.card_univ, Fintype.card_fin,
      card_obsPool]
  have hdfT : ProbabilityTheory.anovaDFTotal (Fin 3 × Fin 14 × Fin 24) = 1007 := by
    rw [ProbabilityTheory.anovaDFTotal_apply, card_obsPool]
  have hmsB : ProbabilityTheory.anovaMSBetween obsGroup obsPerf = 111283 / 9072 := by
    rw [ProbabilityTheory.anovaMSBetween_apply, hssb, hdfB]; norm_num
  have hmsW : ProbabilityTheory.anovaMSWithin obsGroup obsPerf = 336811 / 3039120 := by
    rw [ProbabilityTheory.anovaMSWithin_apply, hssw, hdfW]; norm_num
  have hfstat : ProbabilityTheory.anovaFStat obsGroup obsPerf = 37279805 / 336811 := by
    rw [ProbabilityTheory.anovaFStat_apply, hmsB, hmsW]; norm_num
  refine ⟨anovaGroupCount_obsGroup, ⟨hm0, hm1, hm2⟩, ⟨hsst, by linarith, by linarith⟩,
    ⟨hssb, by linarith, by linarith⟩, ⟨hssw, by linarith, by linarith⟩,
    ⟨hdfB, hdfW, hdfT⟩, ⟨hmsB, by linarith, by linarith⟩, ⟨hmsW, by linarith, by linarith⟩,
    ⟨hfstat, by linarith, by linarith⟩⟩

/-- Tukey post-hoc pairwise contrast verification across `Data1`, `Data2`, and `Data3` (Table 6):
`Data1` significantly exceeds both `Data2` (`47 / 144 ≈ 0.32639`) and `Data3` (`169 / 504 ≈
0.33532`), whereas `Data2` and `Data3` differ by only `1 / 112 ≈ 0.00893` with `0` inside the
simultaneous confidence interval for any studentized range quantile `q ∈ [3.314, 3.315]`. -/
theorem table6_tukey_contrasts :
    (ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 1 = 47 / 144 ∧
     32638 / 100000 < ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 1 ∧
     ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 1 < 32639 / 100000) ∧
    (ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 2 = 169 / 504 ∧
     33531 / 100000 < ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 2 ∧
     ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 2 < 33532 / 100000) ∧
    (ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 1 2 = 1 / 112 ∧
     892 / 100000 < ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 1 2 ∧
     ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 1 2 < 893 / 100000) ∧
    (∀ (c₁ c₂ : Fin 3),
      181614 / 10000000 < ProbabilityTheory.tukeyStdError obsGroup obsPerf c₁ c₂ ∧
      ProbabilityTheory.tukeyStdError obsGroup obsPerf c₁ c₂ < 181615 / 10000000) ∧
    (∀ q : ℝ, 3314 / 1000 ≤ q → q ≤ 3315 / 1000 →
      (0 : ℝ) ∉ Set.Icc (ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 1 q)
        (ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 1 q) ∧
      (0 : ℝ) ∉ Set.Icc (ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 2 q)
        (ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 2 q) ∧
      (0 : ℝ) ∈ Set.Icc (ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 1 2 q)
        (ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 1 2 q)) ∧
    (let q₀ : ℝ := 33145 / 10000
     26619 / 100000 < ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 1 q₀ ∧
     ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 1 q₀ < 26620 / 100000 ∧
     38658 / 100000 < ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 1 q₀ ∧
     ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 1 q₀ < 38659 / 100000 ∧
     27512 / 100000 < ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 2 q₀ ∧
     ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 0 2 q₀ < 27513 / 100000 ∧
     39551 / 100000 < ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 2 q₀ ∧
     ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 0 2 q₀ < 39552 / 100000 ∧
     -5127 / 100000 < ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 1 2 q₀ ∧
     ProbabilityTheory.tukeyLowerCI obsGroup obsPerf 1 2 q₀ < -5126 / 100000 ∧
     6912 / 100000 < ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 1 2 q₀ ∧
     ProbabilityTheory.tukeyUpperCI obsGroup obsPerf 1 2 q₀ < 6913 / 100000) := by
  obtain ⟨_, ⟨hm0, hm1, hm2⟩, _, _, _, _, _, ⟨hmsW, _⟩, _⟩ := table5_anova_exact
  have hd01 : ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 1 = 47 / 144 := by
    rw [ProbabilityTheory.tukeyMeanDiff_apply, hm0, hm1]; norm_num
  have hd02 : ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 0 2 = 169 / 504 := by
    rw [ProbabilityTheory.tukeyMeanDiff_apply, hm0, hm2]; norm_num
  have hd12 : ProbabilityTheory.tukeyMeanDiff obsGroup obsPerf 1 2 = 1 / 112 := by
    rw [ProbabilityTheory.tukeyMeanDiff_apply, hm1, hm2]; norm_num
  have hse : ∀ c₁ c₂ : Fin 3,
      181614 / 10000000 < ProbabilityTheory.tukeyStdError obsGroup obsPerf c₁ c₂ ∧
      ProbabilityTheory.tukeyStdError obsGroup obsPerf c₁ c₂ < 181615 / 10000000 := by
    intro c₁ c₂
    rw [ProbabilityTheory.tukeyStdError_eq_balanced obsGroup obsPerf
      (anovaGroupCount_obsGroup c₁) (anovaGroupCount_obsGroup c₂), hmsW]
    refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have hse01 := hse 0 1
  have hse02 := hse 0 2
  have hse12 := hse 1 2
  refine ⟨⟨hd01, by linarith, by linarith⟩, ⟨hd02, by linarith, by linarith⟩,
    ⟨hd12, by linarith, by linarith⟩, hse, fun q hq1 hq2 ↦ ?_, ?_⟩
  · have hq0 : (0 : ℝ) ≤ q := by linarith
    have hub01 : q * ProbabilityTheory.tukeyStdError obsGroup obsPerf 0 1 ≤
        (3315 / 1000) * (181615 / 10000000) :=
      mul_le_mul hq2 hse01.2.le (by linarith [hse01.1]) (by norm_num)
    have hub02 : q * ProbabilityTheory.tukeyStdError obsGroup obsPerf 0 2 ≤
        (3315 / 1000) * (181615 / 10000000) :=
      mul_le_mul hq2 hse02.2.le (by linarith [hse02.1]) (by norm_num)
    have hlb12 : (3314 / 1000) * (181614 / 10000000) ≤
        q * ProbabilityTheory.tukeyStdError obsGroup obsPerf 1 2 :=
      mul_le_mul hq1 hse12.1.le (by norm_num) hq0
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.mem_Icc, not_and_or]; left
      rw [ProbabilityTheory.tukeyLowerCI_apply, hd01]; linarith
    · rw [Set.mem_Icc, not_and_or]; left
      rw [ProbabilityTheory.tukeyLowerCI_apply, hd02]; linarith
    · rw [ProbabilityTheory.mem_tukeyCI_iff, hd12, zero_sub, abs_neg,
        abs_of_pos (by norm_num)]
      linarith
  · dsimp only
    rw [ProbabilityTheory.tukeyLowerCI_apply, ProbabilityTheory.tukeyUpperCI_apply,
      ProbabilityTheory.tukeyLowerCI_apply, ProbabilityTheory.tukeyUpperCI_apply,
      ProbabilityTheory.tukeyLowerCI_apply, ProbabilityTheory.tukeyUpperCI_apply,
      hd01, hd02, hd12]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end AnovaAndTukey

end Papers.arxiv_2603_03613
