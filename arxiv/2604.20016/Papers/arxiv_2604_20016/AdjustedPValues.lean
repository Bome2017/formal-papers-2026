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

public import Papers.arxiv_2604_20016.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 5: Adjusted $p$-Values

Formalizes Section 5 (`\label{adjs}`) and the Section 10.4 proof of Proposition 5.1 of Li and Guo,
*Weighted Holm Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`).
(The clinical trial case studies of Section 8 are formalized in
`Papers.arxiv_2604_20016.ClinicalExamples`.)

## Main declarations

- Stepwise adjusted $p$-value building blocks: `stepProduct`, `orderedAdjustedPValueWithPerm`,
  `adjustedPValueWithPerm`, `whpOrderedAdjustedPValue`, `whpAdjustedPValue`,
  `wapOrderedAdjustedPValue`, `wapAdjustedPValue`.
- Stepwise recurrences and decision equivalences: `orderedAdjustedPValueWithPerm_zero`,
  `orderedAdjustedPValueWithPerm_succ`, `orderedAdjustedPValueWithPerm_succ_of_le_one`,
  `whpAdjustedPValue_le_iff_mem_whpRejectSet`, `wapAdjustedPValue_le_iff_mem_wapRejectSet`,
  `adjustedPValueWithPerm_eq_of_monotone`, `adjustedPValueWithPerm_eq_whpAdjustedPValue`.
- Uniform WHP dominance: `exists_rawRank_le_and_stepProduct_le`,
  `whpAdjustedPValue_le_wapAdjustedPValue`, `wapRejectSet_subset_whpRejectSet_of_adjustedPValue`.
- Three-hypothesis illustration: `example5_1Weight`, `example5_1PValue`,
  `wapAdjustedPValue_example5_1`, `whpAdjustedPValue_example5_1`, `rejectSets_example5_1`.
- Literal uncapped recurrence and counterexample: `uncappedOrderedAdjustedPValueWithPerm`,
  `uncappedAdjustedPValueWithPerm`, `uncappedWhpAdjustedPValue`, `uncappedWapAdjustedPValue`,
  `uncappedOrderedAdjustedPValueWithPerm_eq_orderedAdjustedPValueWithPerm`,
  `uncappedCounterWeight`, `uncappedCounterPValue`, `uncappedWhpAdjustedPValue_gt_one_and_gt_wap`.

## Source correspondence

From `WHP_R1.tex`:
- Section 5 (`\label{adjs}`, lines 410–442): `stepProduct`, `orderedAdjustedPValueWithPerm`,
  `adjustedPValueWithPerm`, `whpOrderedAdjustedPValue`, `whpAdjustedPValue`,
  `wapOrderedAdjustedPValue`, `wapAdjustedPValue`, `whpAdjustedPValue_le_iff_mem_whpRejectSet`,
  `wapAdjustedPValue_le_iff_mem_wapRejectSet`, `adjustedPValueWithPerm_eq_of_monotone`,
  `adjustedPValueWithPerm_eq_whpAdjustedPValue`, `uncappedOrderedAdjustedPValueWithPerm`,
  `uncappedWhpAdjustedPValue`, `uncappedWapAdjustedPValue`,
  `uncappedOrderedAdjustedPValueWithPerm_eq_orderedAdjustedPValueWithPerm`,
  `uncappedWhpAdjustedPValue_gt_one_and_gt_wap`.
- Proposition 5.1 (`\label{adjprop}`, lines 437–442) and Section 10.4 (Proof of Proposition 5.1,
  lines 901–953): `exists_rawRank_le_and_stepProduct_le`, `whpAdjustedPValue_le_wapAdjustedPValue`,
  `wapRejectSet_subset_whpRejectSet_of_adjustedPValue`.
- Example 5.1 (`\label{ex4}`, lines 447–458): `example5_1Weight`, `example5_1PValue`,
  `example5_1WeightedPerm`, `rawSort_example5_1`, `weightedSort_example5_1`,
  `wapAdjustedPValue_example5_1`, `whpAdjustedPValue_example5_1`, `rejectSets_example5_1`.

## Stepwise truncation note

In Section 5 (`WHP_R1.tex:420-435`), the displayed recurrences for
$\tilde{P}_{(i)}^{\,\mathrm{adj}}$ and $P_{(i)}^{\,\mathrm{adj}}$ apply the outer
$\min\{\cdot, 1\}$ truncation only at $i = 1$, whereas the proof of Proposition 5.1 in Section 10.4
(`WHP_R1.tex:938-941`) truncates every step $r$ at $1$ via
$\min\{\tilde{P}_{(r)} \sum_{k=r}^m w_{(k)}^*, 1\}$. As verified by `uncappedCounterWeight` and
`uncappedCounterPValue` (`uncappedWhpAdjustedPValue_gt_one_and_gt_wap`), omitting the cap for
$i \ge 2$ can produce values strictly exceeding $1$ ($\tilde{P}_1^{\,\mathrm{adj}} = 209/200$) and
reverse the inequality of Proposition 5.1 ($P_1^{\,\mathrm{adj}} = 1 < 209/200$). Accordingly,
`orderedAdjustedPValueWithPerm` truncates at $1$ at every rank, agreeing with the uncapped
recurrence whenever all step products at ranks $i \ge 2$ are at most $1$
(`uncappedOrderedAdjustedPValueWithPerm_eq_orderedAdjustedPValueWithPerm`). See
`README.md` (`## Formalization Notes`) for further discussion.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Stepwise Adjusted $p$-Values Along an Ordering -/

/-- The unadjusted step product $\tilde{P}_{\sigma(j)} \sum_{k=j}^{m} w_{\sigma(k)}$ at rank $j$
along an ordering permutation $\sigma$. -/
noncomputable def stepProduct (w p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) : ℝ :=
  weightedPValue w p (σ j) * tailWeightSum w σ j

theorem stepProduct_apply (w p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    stepProduct w p σ j = weightedPValue w p (σ j) * tailWeightSum w σ j := by
  unfold stepProduct; rfl

theorem stepProduct_nonneg {w p : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    0 ≤ stepProduct w p σ j :=
  mul_nonneg (weightedPValue_nonneg hw hp (σ j)) (tailWeightSum_pos hw σ j).le

theorem stepProduct_le_iff_weightedPValue_le_whpCriticalValue {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    stepProduct w p σ j ≤ α ↔ weightedPValue w p (σ j) ≤ whpCriticalValue w α σ j := by
  rw [stepProduct_apply, whpCriticalValue_apply, le_div_iff₀ (tailWeightSum_pos hw σ j)]

theorem stepProduct_le_iff_le_wapCriticalValue {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    stepProduct w p σ j ≤ α ↔ p (σ j) ≤ wapCriticalValue w α σ j :=
  (stepProduct_le_iff_weightedPValue_le_whpCriticalValue hw α σ j).trans
    (weightedPValue_le_whpCriticalValue_iff hw α p σ j)

/-- The step-down cumulative adjusted $p$-value at rank $i$ along an ordering permutation $\sigma$,
defined as $\min\{\max_{j \le i} (\tilde{P}_{\sigma(j)} \sum_{k=j}^{m} w_{\sigma(k)}), 1\}$. -/
noncomputable def orderedAdjustedPValueWithPerm (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℝ :=
  min ((Finset.Iic i).sup' Finset.nonempty_Iic (stepProduct w p σ)) 1

theorem orderedAdjustedPValueWithPerm_def (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    orderedAdjustedPValueWithPerm w p σ i =
      min ((Finset.Iic i).sup' Finset.nonempty_Iic (stepProduct w p σ)) 1 := by
  unfold orderedAdjustedPValueWithPerm; rfl

theorem orderedAdjustedPValueWithPerm_apply (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    orderedAdjustedPValueWithPerm w p σ i =
      min ((Finset.Iic i).sup' Finset.nonempty_Iic (stepProduct w p σ)) 1 := by
  unfold orderedAdjustedPValueWithPerm; rfl

theorem orderedAdjustedPValueWithPerm_le_one (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    orderedAdjustedPValueWithPerm w p σ i ≤ 1 := by
  rw [orderedAdjustedPValueWithPerm_def]
  exact min_le_right _ 1

theorem orderedAdjustedPValueWithPerm_nonneg {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    0 ≤ orderedAdjustedPValueWithPerm w p σ i := by
  rw [orderedAdjustedPValueWithPerm_def]
  refine le_min ?_ zero_le_one
  exact le_trans (stepProduct_nonneg hw hp σ i)
    (Finset.le_sup' (stepProduct w p σ) (Finset.mem_Iic.mpr le_rfl))

theorem orderedAdjustedPValueWithPerm_mono (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    Monotone (orderedAdjustedPValueWithPerm w p σ) := by
  intro i₁ i₂ hi
  rw [orderedAdjustedPValueWithPerm_def, orderedAdjustedPValueWithPerm_def]
  exact min_le_min_right 1
    (Finset.sup'_mono (stepProduct w p σ) (Finset.Iic_subset_Iic.mpr hi) Finset.nonempty_Iic)

/-- At the initial rank $i$ (satisfying $i \le k$ for all $k$), the cumulative adjusted $p$-value
equals $\min\{\tilde{P}_{\sigma(i)} \sum_{k=i}^{m} w_{\sigma(k)}, 1\}$. -/
theorem orderedAdjustedPValueWithPerm_of_le (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) (hi : ∀ k : Fin m, i ≤ k) :
    orderedAdjustedPValueWithPerm w p σ i = min (stepProduct w p σ i) 1 := by
  have hIic : Finset.Iic i = {i} := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_singleton]
    exact ⟨fun hk ↦ le_antisymm hk (hi k), fun hk ↦ hk ▸ le_rfl⟩
  simp [orderedAdjustedPValueWithPerm_def, hIic]

/-- Initial-rank formula for `orderedAdjustedPValueWithPerm` at rank `0 : Fin (n + 1)`. -/
theorem orderedAdjustedPValueWithPerm_zero {n : ℕ} (w p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    orderedAdjustedPValueWithPerm w p σ 0 = min (stepProduct w p σ 0) 1 :=
  orderedAdjustedPValueWithPerm_of_le w p σ 0 Fin.zero_le

/-- Step-down recurrence for `orderedAdjustedPValueWithPerm` at rank `Fin.succ j`, capped at $1$:
$\tilde{P}_{(j+1)}^{\,\mathrm{adj}} =
\min\{\max\{\tilde{P}_{\sigma(j+1)} \sum_{k=j+1}^{m} w_{\sigma(k)},
\tilde{P}_{(j)}^{\,\mathrm{adj}}\}, 1\}$. -/
theorem orderedAdjustedPValueWithPerm_succ {n : ℕ} (w p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    orderedAdjustedPValueWithPerm w p σ (Fin.succ j) =
      min (max (stepProduct w p σ (Fin.succ j))
        (orderedAdjustedPValueWithPerm w p σ (Fin.castSucc j))) 1 := by
  have hIic : Finset.Iic (Fin.succ j) =
      insert (Fin.succ j) (Finset.Iic (Fin.castSucc j)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert]
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hsup : (Finset.Iic (Fin.succ j)).sup' Finset.nonempty_Iic (stepProduct w p σ) =
      max (stepProduct w p σ (Fin.succ j))
        ((Finset.Iic (Fin.castSucc j)).sup' Finset.nonempty_Iic (stepProduct w p σ)) := by
    simp only [hIic, Finset.sup'_insert Finset.nonempty_Iic]
  rw [orderedAdjustedPValueWithPerm_def, hsup, orderedAdjustedPValueWithPerm_def,
    min_max_distrib_right, min_max_distrib_right, min_eq_left (min_le_right _ 1)]

/-- Uncapped step-down recurrence for `orderedAdjustedPValueWithPerm` when the current step product
does not exceed $1$. -/
theorem orderedAdjustedPValueWithPerm_succ_of_le_one {n : ℕ} (w p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n)
    (h : stepProduct w p σ (Fin.succ j) ≤ 1) :
    orderedAdjustedPValueWithPerm w p σ (Fin.succ j) =
      max (stepProduct w p σ (Fin.succ j))
        (orderedAdjustedPValueWithPerm w p σ (Fin.castSucc j)) := by
  rw [orderedAdjustedPValueWithPerm_succ]
  exact min_eq_left (max_le h (orderedAdjustedPValueWithPerm_le_one w p σ (Fin.castSucc j)))

/-- The hypothesis-indexed adjusted $p$-value for hypothesis $h \in \{1, \ldots, m\}$ along an
ordering permutation $\sigma$. -/
noncomputable def adjustedPValueWithPerm (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) : ℝ :=
  orderedAdjustedPValueWithPerm w p σ (σ.symm h)

@[simp]
theorem adjustedPValueWithPerm_apply (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    adjustedPValueWithPerm w p σ h = orderedAdjustedPValueWithPerm w p σ (σ.symm h) := by
  unfold adjustedPValueWithPerm; rfl

theorem adjustedPValueWithPerm_le_one (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    adjustedPValueWithPerm w p σ h ≤ 1 := by
  rw [adjustedPValueWithPerm_apply]
  exact orderedAdjustedPValueWithPerm_le_one w p σ (σ.symm h)

theorem adjustedPValueWithPerm_nonneg {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    0 ≤ adjustedPValueWithPerm w p σ h := by
  rw [adjustedPValueWithPerm_apply]
  exact orderedAdjustedPValueWithPerm_nonneg hw hp σ (σ.symm h)

/-- The WHP ordered adjusted weighted $p$-value $\tilde{P}_{(i)}^{\,\mathrm{adj}}$ for the $i$-th
ordered hypothesis $H_{(i)}^*$ under `weightedSort w p`. -/
noncomputable def whpOrderedAdjustedPValue (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  orderedAdjustedPValueWithPerm w p (weightedSort w p) i

@[simp]
theorem whpOrderedAdjustedPValue_apply (w p : Fin m → ℝ) (i : Fin m) :
    whpOrderedAdjustedPValue w p i =
      orderedAdjustedPValueWithPerm w p (weightedSort w p) i := by
  unfold whpOrderedAdjustedPValue; rfl

theorem whpOrderedAdjustedPValue_mono (w p : Fin m → ℝ) :
    Monotone (whpOrderedAdjustedPValue w p) := by
  intro i₁ i₂ hi
  rw [whpOrderedAdjustedPValue_apply, whpOrderedAdjustedPValue_apply]
  exact orderedAdjustedPValueWithPerm_mono w p (weightedSort w p) hi

/-- The WHP hypothesis-indexed adjusted weighted $p$-value $\tilde{P}_h^{\,\mathrm{adj}}$ for
hypothesis $H_h$. -/
noncomputable def whpAdjustedPValue (w p : Fin m → ℝ) (h : Fin m) : ℝ :=
  adjustedPValueWithPerm w p (weightedSort w p) h

@[simp]
theorem whpAdjustedPValue_apply (w p : Fin m → ℝ) (h : Fin m) :
    whpAdjustedPValue w p h = adjustedPValueWithPerm w p (weightedSort w p) h := by
  unfold whpAdjustedPValue; rfl

theorem whpAdjustedPValue_nonneg {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (h : Fin m) :
    0 ≤ whpAdjustedPValue w p h := by
  rw [whpAdjustedPValue_apply]
  exact adjustedPValueWithPerm_nonneg hw hp (weightedSort w p) h

theorem whpAdjustedPValue_le_one (w p : Fin m → ℝ) (h : Fin m) :
    whpAdjustedPValue w p h ≤ 1 := by
  rw [whpAdjustedPValue_apply]
  exact adjustedPValueWithPerm_le_one w p (weightedSort w p) h

/-- The WAP ordered adjusted $p$-value $P_{(i)}^{\,\mathrm{adj}}$ for the $i$-th ordered hypothesis
$H_{(i)}$ under `rawSort p`. -/
noncomputable def wapOrderedAdjustedPValue (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  orderedAdjustedPValueWithPerm w p (rawSort p) i

@[simp]
theorem wapOrderedAdjustedPValue_apply (w p : Fin m → ℝ) (i : Fin m) :
    wapOrderedAdjustedPValue w p i =
      orderedAdjustedPValueWithPerm w p (rawSort p) i := by
  unfold wapOrderedAdjustedPValue; rfl

theorem wapOrderedAdjustedPValue_mono (w p : Fin m → ℝ) :
    Monotone (wapOrderedAdjustedPValue w p) := by
  intro i₁ i₂ hi
  rw [wapOrderedAdjustedPValue_apply, wapOrderedAdjustedPValue_apply]
  exact orderedAdjustedPValueWithPerm_mono w p (rawSort p) hi

/-- The WAP hypothesis-indexed adjusted $p$-value $P_h^{\,\mathrm{adj}}$ for hypothesis $H_h$. -/
noncomputable def wapAdjustedPValue (w p : Fin m → ℝ) (h : Fin m) : ℝ :=
  adjustedPValueWithPerm w p (rawSort p) h

@[simp]
theorem wapAdjustedPValue_apply (w p : Fin m → ℝ) (h : Fin m) :
    wapAdjustedPValue w p h = adjustedPValueWithPerm w p (rawSort p) h := by
  unfold wapAdjustedPValue; rfl

theorem wapAdjustedPValue_nonneg {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (h : Fin m) :
    0 ≤ wapAdjustedPValue w p h := by
  rw [wapAdjustedPValue_apply]
  exact adjustedPValueWithPerm_nonneg hw hp (rawSort p) h

theorem wapAdjustedPValue_le_one (w p : Fin m → ℝ) (h : Fin m) :
    wapAdjustedPValue w p h ≤ 1 := by
  rw [wapAdjustedPValue_apply]
  exact adjustedPValueWithPerm_le_one w p (rawSort p) h

/-! ### Literal Uncapped Stepwise Recurrence and Counterexample -/

private noncomputable def uncappedAux (w p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℕ → ℝ
  | 0 => if h : 0 < m then min (stepProduct w p σ ⟨0, h⟩) 1 else 0
  | k + 1 =>
    if h : k + 1 < m then
      max (stepProduct w p σ ⟨k + 1, h⟩) (uncappedAux w p σ k)
    else
      uncappedAux w p σ k

/-- The literal uncapped step-down recurrence matching the piecewise display formulas in the
source text: capped by $1$ only at the initial step and uncapped at subsequent steps. -/
noncomputable def uncappedOrderedAdjustedPValueWithPerm (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℝ :=
  uncappedAux w p σ i.1

/-- Initial-step formula for the uncapped recurrence at rank `0 : Fin (n + 1)`. -/
theorem uncappedOrderedAdjustedPValueWithPerm_zero {n : ℕ} (w p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    uncappedOrderedAdjustedPValueWithPerm w p σ 0 = min (stepProduct w p σ 0) 1 := by
  unfold uncappedOrderedAdjustedPValueWithPerm uncappedAux
  simp

/-- Recursive step for the uncapped recurrence at rank `Fin.succ j`, omitting the outer
$\min\{\cdot, 1\}$ cap. -/
theorem uncappedOrderedAdjustedPValueWithPerm_succ {n : ℕ} (w p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    uncappedOrderedAdjustedPValueWithPerm w p σ (Fin.succ j) =
      max (stepProduct w p σ (Fin.succ j))
        (uncappedOrderedAdjustedPValueWithPerm w p σ (Fin.castSucc j)) := by
  unfold uncappedOrderedAdjustedPValueWithPerm
  rw [Fin.val_succ, Fin.val_castSucc]
  conv_lhs => unfold uncappedAux
  have hlt : (j : ℕ) + 1 < n + 1 := by omega
  simp [hlt]
  rfl

/-- The hypothesis-indexed adjusted $p$-value along $\sigma$ induced by the uncapped recurrence. -/
noncomputable def uncappedAdjustedPValueWithPerm (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) : ℝ :=
  uncappedOrderedAdjustedPValueWithPerm w p σ (σ.symm h)

@[simp]
theorem uncappedAdjustedPValueWithPerm_apply (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    uncappedAdjustedPValueWithPerm w p σ h =
      uncappedOrderedAdjustedPValueWithPerm w p σ (σ.symm h) := by
  unfold uncappedAdjustedPValueWithPerm; rfl

/-- The uncapped WHP adjusted weighted $p$-value for hypothesis $H_h$. -/
noncomputable def uncappedWhpAdjustedPValue (w p : Fin m → ℝ) (h : Fin m) : ℝ :=
  uncappedAdjustedPValueWithPerm w p (weightedSort w p) h

@[simp]
theorem uncappedWhpAdjustedPValue_apply (w p : Fin m → ℝ) (h : Fin m) :
    uncappedWhpAdjustedPValue w p h =
      uncappedAdjustedPValueWithPerm w p (weightedSort w p) h := by
  unfold uncappedWhpAdjustedPValue; rfl

/-- The uncapped WAP adjusted $p$-value for hypothesis $H_h$. -/
noncomputable def uncappedWapAdjustedPValue (w p : Fin m → ℝ) (h : Fin m) : ℝ :=
  uncappedAdjustedPValueWithPerm w p (rawSort p) h

@[simp]
theorem uncappedWapAdjustedPValue_apply (w p : Fin m → ℝ) (h : Fin m) :
    uncappedWapAdjustedPValue w p h =
      uncappedAdjustedPValueWithPerm w p (rawSort p) h := by
  unfold uncappedWapAdjustedPValue; rfl

/-- Whenever every step product after the initial rank is at most $1$, the uncapped recurrence
agrees with the repaired capped definition `orderedAdjustedPValueWithPerm`. -/
theorem uncappedOrderedAdjustedPValueWithPerm_eq_orderedAdjustedPValueWithPerm {n : ℕ}
    (w p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (hle : ∀ j : Fin n, stepProduct w p σ (Fin.succ j) ≤ 1) (i : Fin (n + 1)) :
    uncappedOrderedAdjustedPValueWithPerm w p σ i =
      orderedAdjustedPValueWithPerm w p σ i := by
  induction i using Fin.induction with
  | zero =>
    rw [uncappedOrderedAdjustedPValueWithPerm_zero, orderedAdjustedPValueWithPerm_zero]
  | succ j ih =>
    rw [uncappedOrderedAdjustedPValueWithPerm_succ,
      orderedAdjustedPValueWithPerm_succ_of_le_one w p σ j (hle j), ih]

/-! ### Decision Equivalence with WHP and WAP -/

/-- For any significance level $\alpha < 1$, the cumulative adjusted $p$-value at rank $i$ is at
most $\alpha$ if and only if every step product up to rank $i$ is at most $\alpha$. -/
theorem orderedAdjustedPValueWithPerm_le_iff (w p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) {α : ℝ} (hα : α < 1) :
    orderedAdjustedPValueWithPerm w p σ i ≤ α ↔
      ∀ j ≤ i, stepProduct w p σ j ≤ α := by
  rw [orderedAdjustedPValueWithPerm_def, min_le_iff]
  have hnot : ¬ (1 ≤ α) := not_le.mpr hα
  simp only [hnot, or_false, Finset.sup'_le_iff, Finset.mem_Iic]

/-- Comparing `adjustedPValueWithPerm` against $\alpha < 1$ yields the exact same decision as
`whpRejectSetWithPerm` whenever $w_i > 0$. -/
theorem adjustedPValueWithPerm_le_iff_mem_whpRejectSetWithPerm {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin m)) (h : Fin m) {α : ℝ} (hα : α < 1) :
    adjustedPValueWithPerm w p σ h ≤ α ↔ h ∈ whpRejectSetWithPerm w α p σ := by
  rw [adjustedPValueWithPerm_apply, orderedAdjustedPValueWithPerm_le_iff w p σ (σ.symm h) hα,
    mem_whpRejectSetWithPerm_iff]
  exact forall₂_congr fun j _ ↦ stepProduct_le_iff_weightedPValue_le_whpCriticalValue hw α σ j

/-- Comparing `adjustedPValueWithPerm` against $\alpha < 1$ yields the exact same decision as
`wapRejectSetWithPerm` whenever $w_i > 0$. -/
theorem adjustedPValueWithPerm_le_iff_mem_wapRejectSetWithPerm {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin m)) (h : Fin m) {α : ℝ} (hα : α < 1) :
    adjustedPValueWithPerm w p σ h ≤ α ↔ h ∈ wapRejectSetWithPerm w α p σ := by
  rw [adjustedPValueWithPerm_apply, orderedAdjustedPValueWithPerm_le_iff w p σ (σ.symm h) hα,
    mem_wapRejectSetWithPerm_iff]
  exact forall₂_congr fun j _ ↦ stepProduct_le_iff_le_wapCriticalValue hw α σ j

/-- For any $\alpha < 1$ and positive weights $w_i > 0$, $\tilde{P}_h^{\,\mathrm{adj}} \le \alpha$
if and only if WHP rejects $H_h$. -/
theorem whpAdjustedPValue_le_iff_mem_whpRejectSet {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (h : Fin m) {α : ℝ} (hα : α < 1) :
    whpAdjustedPValue w p h ≤ α ↔ h ∈ whpRejectSet w α p := by
  rw [whpAdjustedPValue_apply, whpRejectSet_def]
  exact adjustedPValueWithPerm_le_iff_mem_whpRejectSetWithPerm hw (weightedSort w p) h hα

/-- For any $\alpha < 1$ and positive weights $w_i > 0$, $P_h^{\,\mathrm{adj}} \le \alpha$ if and
only if WAP rejects $H_h$. -/
theorem wapAdjustedPValue_le_iff_mem_wapRejectSet {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (h : Fin m) {α : ℝ} (hα : α < 1) :
    wapAdjustedPValue w p h ≤ α ↔ h ∈ wapRejectSet w α p := by
  rw [wapAdjustedPValue_apply, wapRejectSet_def]
  exact adjustedPValueWithPerm_le_iff_mem_wapRejectSetWithPerm hw (rawSort p) h hα

/-- Tie-invariance of WHP adjusted weighted $p$-values: any two permutations sorting the weighted
$p$-values in nondecreasing order yield identical hypothesis-indexed adjusted weighted
$p$-values. -/
theorem adjustedPValueWithPerm_eq_of_monotone {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h₁ : Monotone (weightedPValue w p ∘ σ₁))
    (h₂ : Monotone (weightedPValue w p ∘ σ₂)) (h : Fin m) :
    adjustedPValueWithPerm w p σ₁ h = adjustedPValueWithPerm w p σ₂ h := by
  suffices hle : ∀ (τ₁ τ₂ : Equiv.Perm (Fin m)),
      Monotone (weightedPValue w p ∘ τ₁) →
      Monotone (weightedPValue w p ∘ τ₂) →
      adjustedPValueWithPerm w p τ₂ h ≤ adjustedPValueWithPerm w p τ₁ h from
    le_antisymm (hle σ₂ σ₁ h₂ h₁) (hle σ₁ σ₂ h₁ h₂)
  intro τ₁ τ₂ hτ₁ hτ₂
  by_cases hlt : adjustedPValueWithPerm w p τ₁ h < 1
  · have h0 : 0 ≤ adjustedPValueWithPerm w p τ₁ h :=
      adjustedPValueWithPerm_nonneg hw hp τ₁ h
    rw [adjustedPValueWithPerm_le_iff_mem_whpRejectSetWithPerm hw τ₂ h hlt,
      whpRejectSetWithPerm_eq_of_monotone hw h0 p hτ₂ hτ₁,
      ← adjustedPValueWithPerm_le_iff_mem_whpRejectSetWithPerm hw τ₁ h hlt]
  · push Not at hlt
    exact (adjustedPValueWithPerm_le_one w p τ₂ h).trans hlt

/-- Any permutation sorting the weighted $p$-values in nondecreasing order yields the canonical
`whpAdjustedPValue`. -/
theorem adjustedPValueWithPerm_eq_whpAdjustedPValue {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    {σ : Equiv.Perm (Fin m)} (hσ : Monotone (weightedPValue w p ∘ σ)) (h : Fin m) :
    adjustedPValueWithPerm w p σ h = whpAdjustedPValue w p h := by
  rw [whpAdjustedPValue_apply]
  exact adjustedPValueWithPerm_eq_of_monotone hw hp hσ (monotone_weightedSort w p) h

/-! ### Rank-Matching Construction and Uniform WHP Dominance -/

/-- Rank-matching construction: for any hypothesis $h$ with weighted rank $r$ and raw rank $i$, and
any weighted rank $r' \le r$, there exists a raw rank $s \le i$ such that
$\tilde{P}_{(r')} \le P_{(s)} / w_{(s)}$,
$\sum_{k=r'}^{m} w_{(k)}^* \le \sum_{\ell=s}^{m} w_{(\ell)}$, and
$\tilde{P}_{(r')} \sum_{k=r'}^{m} w_{(k)}^* \le \frac{P_{(s)}}{w_{(s)}} \sum_{\ell=s}^{m}
w_{(\ell)}$. -/
theorem exists_rawRank_le_and_stepProduct_le {w p : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (hp : ∀ j, 0 ≤ p j) (h : Fin m)
    {r' : Fin m} (hr' : r' ≤ (weightedSort w p).symm h) :
    ∃ s ≤ (rawSort p).symm h,
      weightedPValue w p (weightedSort w p r') ≤ weightedPValue w p (rawSort p s) ∧
      tailWeightSum w (weightedSort w p) r' ≤ tailWeightSum w (rawSort p) s ∧
      stepProduct w p (weightedSort w p) r' ≤ stepProduct w p (rawSort p) s := by
  classical
  set σw := weightedSort w p
  set σr := rawSort p
  set i := σr.symm h
  let S : Finset (Fin m) :=
    Finset.univ.filter fun l : Fin m ↦ weightedPValue w p (σw r') ≤ weightedPValue w p (σr l)
  have hi_mem : i ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hmono : weightedPValue w p (σw r') ≤ weightedPValue w p (σw (σw.symm h)) :=
      monotone_weightedSort w p hr'
    simpa [σw, σr, i] using hmono
  have hSne : S.Nonempty := ⟨i, hi_mem⟩
  set s := S.min' hSne
  have hs_mem : s ∈ S := Finset.min'_mem S hSne
  have hs_le_i : s ≤ i := Finset.min'_le S i hi_mem
  have hwp_le : weightedPValue w p (σw r') ≤ weightedPValue w p (σr s) :=
    (Finset.mem_filter.mp hs_mem).2
  have htail_le : tailWeightSum w σw r' ≤ tailWeightSum w σr s := by
    rw [tailWeightSum_apply, tailWeightSum_apply]
    rw [← Finset.sum_image (f := w) (g := σw) (fun x _ y _ hxy ↦ σw.injective hxy)]
    rw [← Finset.sum_image (f := w) (g := σr) (fun x _ y _ hxy ↦ σr.injective hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ (hw x).le)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ici] at hk
    have hwk : weightedPValue w p (σw r') ≤ weightedPValue w p (σw k) :=
      monotone_weightedSort w p hk
    have hwk' : weightedPValue w p (σw r') ≤ weightedPValue w p (σr (σr.symm (σw k))) := by
      simpa [σr] using hwk
    have hs_le_k : s ≤ σr.symm (σw k) :=
      Finset.min'_le S (σr.symm (σw k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk'⟩)
    exact Finset.mem_image.mpr ⟨σr.symm (σw k), Finset.mem_Ici.mpr hs_le_k, by simp [σr]⟩
  have hstep_le : stepProduct w p σw r' ≤ stepProduct w p σr s := by
    rw [stepProduct_apply, stepProduct_apply]
    exact mul_le_mul hwp_le htail_le (tailWeightSum_pos hw σw r').le
      (weightedPValue_nonneg hw hp (σr s))
  exact ⟨s, hs_le_i, hwp_le, htail_le, hstep_le⟩

/-- For every hypothesis $H_h$ ($h \in \{1, \ldots, m\}$), the adjusted weighted $p$-value under
WHP is less than or equal to the corresponding adjusted $p$-value under WAP:
$\tilde{P}_h^{\,\mathrm{adj}} \le P_h^{\,\mathrm{adj}}$. -/
theorem whpAdjustedPValue_le_wapAdjustedPValue {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (h : Fin m) :
    whpAdjustedPValue w p h ≤ wapAdjustedPValue w p h := by
  simp only [whpAdjustedPValue_apply, wapAdjustedPValue_apply, adjustedPValueWithPerm_apply,
    orderedAdjustedPValueWithPerm_def]
  refine min_le_min_right 1 ?_
  rw [Finset.sup'_le_iff]
  intro r' hr'
  rw [Finset.mem_Iic] at hr'
  rcases exists_rawRank_le_and_stepProduct_le hw hp h hr' with ⟨s, hs_le, -, -, hstep_le⟩
  exact hstep_le.trans
    (Finset.le_sup' (stepProduct w p (rawSort p)) (Finset.mem_Iic.mpr hs_le))

/-- Any hypothesis rejected by WAP at level $\alpha < 1$ is also rejected by WHP, derived from
the adjusted $p$-value inequality $\tilde{P}_h^{\,\mathrm{adj}} \le P_h^{\,\mathrm{adj}}$. -/
theorem wapRejectSet_subset_whpRejectSet_of_adjustedPValue {w p : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) {α : ℝ} (hα : α < 1) :
    wapRejectSet w α p ⊆ whpRejectSet w α p := by
  intro h hh
  rw [← whpAdjustedPValue_le_iff_mem_whpRejectSet hw h hα]
  rw [← wapAdjustedPValue_le_iff_mem_wapRejectSet hw h hα] at hh
  exact (whpAdjustedPValue_le_wapAdjustedPValue hw hp h).trans hh

/-! ### Three-Hypothesis Adjusted $p$-Value Example and Uncapped Counterexample -/

/-- The weight vector $w = (1, 2, 3)$ for the three-hypothesis adjusted $p$-value illustration. -/
def example5_1Weight : Fin 3 → ℝ := ![1, 2, 3]

theorem example5_1Weight_def : example5_1Weight = ![1, 2, 3] := by
  unfold example5_1Weight; rfl

/-- The raw $p$-value vector $p = (0.01, 0.014, 0.3)$ for the three-hypothesis adjusted $p$-value
illustration. -/
noncomputable def example5_1PValue : Fin 3 → ℝ := ![1 / 100, 14 / 1000, 3 / 10]

theorem example5_1PValue_def : example5_1PValue = ![1 / 100, 14 / 1000, 3 / 10] := by
  unfold example5_1PValue; rfl

theorem example5_1Weight_pos (i : Fin 3) : 0 < example5_1Weight i := by
  rw [example5_1Weight_def]
  fin_cases i <;> norm_num

/-- Explicit weighted $p$-value sorting permutation `![1, 0, 2]` on `Fin 3`. -/
def example5_1WeightedPerm : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem example5_1WeightedPerm_apply (i : Fin 3) :
    example5_1WeightedPerm i = ![1, 0, 2] i := by
  unfold example5_1WeightedPerm; rfl

@[simp]
theorem example5_1WeightedPerm_symm_apply (i : Fin 3) :
    example5_1WeightedPerm.symm i = ![1, 0, 2] i := by
  unfold example5_1WeightedPerm; rfl

theorem rawSort_example5_1 : rawSort example5_1PValue = Equiv.refl (Fin 3) := by
  symm
  refine eq_rawSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, Equiv.refl_apply, example5_1PValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

theorem weightedSort_example5_1 :
    weightedSort example5_1Weight example5_1PValue = example5_1WeightedPerm := by
  symm
  refine eq_weightedSort_of_strictMono ?_
  intro i j hij
  simp only [Function.comp_apply, weightedPValue_apply, example5_1WeightedPerm_apply,
    example5_1Weight_def, example5_1PValue_def]
  fin_cases i <;> fin_cases j <;>
    (try (revert hij; decide)) <;>
    norm_num

/-- Under WAP on `example5_1Weight` and `example5_1PValue`, the adjusted $p$-values are
$P_1^{\,\mathrm{adj}} = 0.06$, $P_2^{\,\mathrm{adj}} = 0.06$, and $P_3^{\,\mathrm{adj}} = 0.3$. -/
theorem wapAdjustedPValue_example5_1 :
    wapAdjustedPValue example5_1Weight example5_1PValue 0 = 6 / 100 ∧
    wapAdjustedPValue example5_1Weight example5_1PValue 1 = 6 / 100 ∧
    wapAdjustedPValue example5_1Weight example5_1PValue 2 = 3 / 10 := by
  have htail2 : tailWeightSum example5_1Weight (Equiv.refl (Fin 3)) 2 = 3 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, tailWeightSum_last, Equiv.refl_apply,
      example5_1Weight_def]
    norm_num
  have htail1 : tailWeightSum example5_1Weight (Equiv.refl (Fin 3)) 1 = 5 := by
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 2) = 2 from rfl, htail2, Equiv.refl_apply, example5_1Weight_def]
    norm_num
  have htail0 : tailWeightSum example5_1Weight (Equiv.refl (Fin 3)) 0 = 6 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 2) = 1 from rfl, htail1, Equiv.refl_apply, example5_1Weight_def]
    norm_num
  have hstep0 : stepProduct example5_1Weight example5_1PValue (Equiv.refl (Fin 3)) 0 =
      6 / 100 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hstep1 : stepProduct example5_1Weight example5_1PValue (Equiv.refl (Fin 3)) 1 =
      35 / 1000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hstep2 : stepProduct example5_1Weight example5_1PValue (Equiv.refl (Fin 3)) 2 =
      3 / 10 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      (Equiv.refl (Fin 3)) 0 = 6 / 100 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      (Equiv.refl (Fin 3)) 1 = 6 / 100 := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 2) = 1 from rfl, show Fin.castSucc (0 : Fin 2) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      (Equiv.refl (Fin 3)) 2 = 3 / 10 := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 2) = 2 from rfl, show Fin.castSucc (1 : Fin 2) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  simp only [wapAdjustedPValue_apply, adjustedPValueWithPerm_apply, rawSort_example5_1]
  exact ⟨hadj0, hadj1, hadj2⟩

/-- Under WHP on `example5_1Weight` and `example5_1PValue`, the adjusted weighted $p$-values are
$\tilde{P}_1^{\,\mathrm{adj}} = 0.042$, $\tilde{P}_2^{\,\mathrm{adj}} = 0.042$, and
$\tilde{P}_3^{\,\mathrm{adj}} = 0.3$. -/
theorem whpAdjustedPValue_example5_1 :
    whpAdjustedPValue example5_1Weight example5_1PValue 0 = 42 / 1000 ∧
    whpAdjustedPValue example5_1Weight example5_1PValue 1 = 42 / 1000 ∧
    whpAdjustedPValue example5_1Weight example5_1PValue 2 = 3 / 10 := by
  have htail2 : tailWeightSum example5_1Weight example5_1WeightedPerm 2 = 3 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, tailWeightSum_last,
      example5_1WeightedPerm_apply, example5_1Weight_def]
    norm_num
  have htail1 : tailWeightSum example5_1Weight example5_1WeightedPerm 1 = 4 := by
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 2) = 2 from rfl, htail2, example5_1WeightedPerm_apply,
      example5_1Weight_def]
    norm_num
  have htail0 : tailWeightSum example5_1Weight example5_1WeightedPerm 0 = 6 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 2) = 1 from rfl, htail1, example5_1WeightedPerm_apply,
      example5_1Weight_def]
    norm_num
  have hstep0 : stepProduct example5_1Weight example5_1PValue example5_1WeightedPerm 0 =
      42 / 1000 := by
    rw [stepProduct_apply, htail0, weightedPValue_apply, example5_1WeightedPerm_apply,
      example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hstep1 : stepProduct example5_1Weight example5_1PValue example5_1WeightedPerm 1 =
      40 / 1000 := by
    rw [stepProduct_apply, htail1, weightedPValue_apply, example5_1WeightedPerm_apply,
      example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hstep2 : stepProduct example5_1Weight example5_1PValue example5_1WeightedPerm 2 =
      3 / 10 := by
    rw [stepProduct_apply, htail2, weightedPValue_apply, example5_1WeightedPerm_apply,
      example5_1Weight_def, example5_1PValue_def]
    norm_num
  have hadj0 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      example5_1WeightedPerm 0 = 42 / 1000 := by
    rw [orderedAdjustedPValueWithPerm_zero, hstep0]; norm_num
  have hadj1 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      example5_1WeightedPerm 1 = 42 / 1000 := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 2) = 1 from rfl, show Fin.castSucc (0 : Fin 2) = 0 from rfl,
      hstep1, hadj0]
    norm_num
  have hadj2 : orderedAdjustedPValueWithPerm example5_1Weight example5_1PValue
      example5_1WeightedPerm 2 = 3 / 10 := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, orderedAdjustedPValueWithPerm_succ,
      show Fin.succ (1 : Fin 2) = 2 from rfl, show Fin.castSucc (1 : Fin 2) = 1 from rfl,
      hstep2, hadj1]
    norm_num
  simp only [whpAdjustedPValue_apply, adjustedPValueWithPerm_apply, weightedSort_example5_1,
    example5_1WeightedPerm_symm_apply]
  exact ⟨hadj1, hadj0, hadj2⟩

/-- At $\alpha = 0.05$ on `example5_1Weight` and `example5_1PValue`, WHP rejects $H_1$ and $H_2$
(`{0, 1}`), while WAP rejects none (`∅`). -/
theorem rejectSets_example5_1 :
    whpRejectSet example5_1Weight (5 / 100) example5_1PValue = {0, 1} ∧
    wapRejectSet example5_1Weight (5 / 100) example5_1PValue = ∅ := by
  have hα : (5 / 100 : ℝ) < 1 := by norm_num
  rcases whpAdjustedPValue_example5_1 with ⟨hw0, hw1, hw2⟩
  rcases wapAdjustedPValue_example5_1 with ⟨ha0, ha1, ha2⟩
  constructor
  · ext i
    rw [← whpAdjustedPValue_le_iff_mem_whpRejectSet example5_1Weight_pos i hα]
    fin_cases i
    · change whpAdjustedPValue example5_1Weight example5_1PValue 0 ≤ 5 / 100 ↔ (0 : Fin 3) ∈ {0, 1}
      rw [hw0]; norm_num
    · change whpAdjustedPValue example5_1Weight example5_1PValue 1 ≤ 5 / 100 ↔ (1 : Fin 3) ∈ {0, 1}
      rw [hw1]; norm_num
    · change whpAdjustedPValue example5_1Weight example5_1PValue 2 ≤ 5 / 100 ↔ (2 : Fin 3) ∈ {0, 1}
      rw [hw2]; simp; norm_num
  · ext i
    rw [← wapAdjustedPValue_le_iff_mem_wapRejectSet example5_1Weight_pos i hα]
    fin_cases i
    · change wapAdjustedPValue example5_1Weight example5_1PValue 0 ≤ 5 / 100 ↔ (0 : Fin 3) ∈ ∅
      rw [ha0]; norm_num
    · change wapAdjustedPValue example5_1Weight example5_1PValue 1 ≤ 5 / 100 ↔ (1 : Fin 3) ∈ ∅
      rw [ha1]; norm_num
    · change wapAdjustedPValue example5_1Weight example5_1PValue 2 ≤ 5 / 100 ↔ (2 : Fin 3) ∈ ∅
      rw [ha2]; norm_num

/-- Counterexample weight vector $w = (1/10, 10, 1)$ showing why the outer $\min\{\cdot, 1\}$ cap
cannot be omitted after the initial step. -/
noncomputable def uncappedCounterWeight : Fin 3 → ℝ :=
  ![1 / 10, 10, 1]

theorem uncappedCounterWeight_def :
    uncappedCounterWeight = ![1 / 10, 10, 1] := by
  unfold uncappedCounterWeight; rfl

/-- Counterexample raw $p$-value vector $p = (0.095, 0.5, 0.99)$ showing why the outer
$\min\{\cdot, 1\}$ cap cannot be omitted after the initial step. -/
noncomputable def uncappedCounterPValue : Fin 3 → ℝ :=
  ![95 / 1000, 1 / 2, 99 / 100]

theorem uncappedCounterPValue_def :
    uncappedCounterPValue = ![95 / 1000, 1 / 2, 99 / 100] := by
  unfold uncappedCounterPValue; rfl

theorem uncappedCounterWeight_pos (i : Fin 3) : 0 < uncappedCounterWeight i := by
  rw [uncappedCounterWeight_def]
  fin_cases i <;> norm_num

theorem uncappedCounterPValue_mem_Ioo (i : Fin 3) :
    uncappedCounterPValue i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uncappedCounterPValue_def]
  fin_cases i <;> norm_num

/-- Under the literal uncapped recurrence on `uncappedCounterWeight` and `uncappedCounterPValue`,
the WHP adjusted value at index `0` equals `209 / 200 > 1` while the WAP adjusted value equals
`1`, simultaneously exceeding `1` and violating uniform WHP dominance. -/
theorem uncappedWhpAdjustedPValue_gt_one_and_gt_wap :
    1 < uncappedWhpAdjustedPValue uncappedCounterWeight uncappedCounterPValue 0 ∧
      uncappedWapAdjustedPValue uncappedCounterWeight uncappedCounterPValue 0 <
        uncappedWhpAdjustedPValue uncappedCounterWeight uncappedCounterPValue 0 := by
  have hraw : rawSort uncappedCounterPValue = Equiv.refl (Fin 3) := by
    symm
    refine eq_rawSort_of_strictMono ?_
    intro i j hij
    simp only [Function.comp_apply, Equiv.refl_apply, uncappedCounterPValue_def]
    fin_cases i <;> fin_cases j <;> (try (revert hij; decide)) <;> norm_num
  have hweighted :
      weightedSort uncappedCounterWeight uncappedCounterPValue = example5_1WeightedPerm := by
    symm
    refine eq_weightedSort_of_strictMono ?_
    intro i j hij
    simp only [Function.comp_apply, weightedPValue_apply, example5_1WeightedPerm_apply,
      uncappedCounterWeight_def, uncappedCounterPValue_def]
    fin_cases i <;> fin_cases j <;> (try (revert hij; decide)) <;> norm_num
  have htail0r : tailWeightSum uncappedCounterWeight (Equiv.refl (Fin 3)) 0 = 111 / 10 := by
    rw [tailWeightSum_zero_eq_sum _ _ _ Fin.zero_le, Fin.sum_univ_three,
      uncappedCounterWeight_def]
    norm_num
  have hstep0r :
      stepProduct uncappedCounterWeight uncappedCounterPValue (Equiv.refl (Fin 3)) 0 =
        2109 / 200 := by
    rw [stepProduct_apply, htail0r, weightedPValue_apply, uncappedCounterWeight_def,
      uncappedCounterPValue_def]
    norm_num
  have hwap0 : uncappedWapAdjustedPValue uncappedCounterWeight uncappedCounterPValue 0 = 1 := by
    rw [uncappedWapAdjustedPValue_apply, uncappedAdjustedPValueWithPerm_apply, hraw,
      Equiv.refl_symm, Equiv.refl_apply, uncappedOrderedAdjustedPValueWithPerm_zero, hstep0r]
    norm_num
  have htail2w : tailWeightSum uncappedCounterWeight example5_1WeightedPerm 2 = 1 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, tailWeightSum_last,
      example5_1WeightedPerm_apply, uncappedCounterWeight_def]
    norm_num
  have htail1w : tailWeightSum uncappedCounterWeight example5_1WeightedPerm 1 = 11 / 10 := by
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, tailWeightSum_castSucc,
      show Fin.succ (1 : Fin 2) = 2 from rfl, htail2w, example5_1WeightedPerm_apply,
      uncappedCounterWeight_def]
    norm_num
  have htail0w : tailWeightSum uncappedCounterWeight example5_1WeightedPerm 0 = 111 / 10 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, tailWeightSum_castSucc,
      show Fin.succ (0 : Fin 2) = 1 from rfl, htail1w, example5_1WeightedPerm_apply,
      uncappedCounterWeight_def]
    norm_num
  have hstep0w :
      stepProduct uncappedCounterWeight uncappedCounterPValue example5_1WeightedPerm 0 =
        555 / 1000 := by
    rw [stepProduct_apply, htail0w, weightedPValue_apply, example5_1WeightedPerm_apply,
      uncappedCounterWeight_def, uncappedCounterPValue_def]
    norm_num
  have hstep1w :
      stepProduct uncappedCounterWeight uncappedCounterPValue example5_1WeightedPerm 1 =
        209 / 200 := by
    rw [stepProduct_apply, htail1w, weightedPValue_apply, example5_1WeightedPerm_apply,
      uncappedCounterWeight_def, uncappedCounterPValue_def]
    norm_num
  have hadj0w : uncappedOrderedAdjustedPValueWithPerm uncappedCounterWeight uncappedCounterPValue
      example5_1WeightedPerm 0 = 555 / 1000 := by
    rw [uncappedOrderedAdjustedPValueWithPerm_zero, hstep0w]; norm_num
  have hadj1w : uncappedOrderedAdjustedPValueWithPerm uncappedCounterWeight uncappedCounterPValue
      example5_1WeightedPerm 1 = 209 / 200 := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, uncappedOrderedAdjustedPValueWithPerm_succ,
      show Fin.succ (0 : Fin 2) = 1 from rfl, show Fin.castSucc (0 : Fin 2) = 0 from rfl,
      hstep1w, hadj0w]
    norm_num
  have hwhp0 :
      uncappedWhpAdjustedPValue uncappedCounterWeight uncappedCounterPValue 0 = 209 / 200 := by
    rw [uncappedWhpAdjustedPValue_apply, uncappedAdjustedPValueWithPerm_apply, hweighted,
      example5_1WeightedPerm_symm_apply]
    exact hadj1w
  exact ⟨by rw [hwhp0]; norm_num, by rw [hwap0, hwhp0]; norm_num⟩

end Papers.arxiv_2604_20016
