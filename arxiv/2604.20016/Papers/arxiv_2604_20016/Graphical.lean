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

public import PaperLib.Statistics.MultipleTesting.Graphical
public import Papers.arxiv_2604_20016.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4: Graphical Representations of WHP and WAP

Formalizes Section 4 (`\label{graphs}`) and Section 10.3 (Proof of Proposition 4.1) of Li and
Guo, *Weighted Holm Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`),
built directly on `Statistics.TestingGraph`, `Statistics.IsRegularTestingGraph`,
`Statistics.graphicalStepUpdate`, `Statistics.weightedGraphOn`, and
`Statistics.initialWeightedGraph` from `PaperLib.Statistics.MultipleTesting.Graphical`.

## Main declarations

- `graphicalRunAux`, `graphicalRejectSetWithPerm`, `graphicalWhpRejectSet`,
  `graphicalWapRejectSet`.
- `tailActiveNat`, `minElemIn_tailActiveNat`, `weightedLocalLevel_tailActiveNat`,
  `graphicalRunAux_weightedGraphOn_tailActiveNat`.
- `graphicalRejectSetWithPerm_eq_wapRejectSetWithPerm`,
  `graphicalRejectSetWithPerm_eq_whpRejectSetWithPerm`,
  `graphicalWhpRejectSet_eq_whpRejectSet`, `graphicalWapRejectSet_eq_wapRejectSet`.
- `ex3Weight`, `ex3Alpha`, `ex3PValue`, `isRegularTestingGraph_ex3_initial`,
  `ex3_initial_locLevel`, `ex3_initial_trans`, `ex3WhpStage1`,
  `isRegularTestingGraph_ex3WhpStage1`, `ex3_whp_stage1`, `ex3WhpStage2`,
  `isRegularTestingGraph_ex3WhpStage2`, `ex3_whp_stage2`, `ex3_wapRejectSet_eq_empty`,
  `ex3_graphicalWapRejectSet_eq_empty`, `ex3_whpRejectSet_eq`,
  `ex3_graphicalWhpRejectSet_eq`.

## Source correspondence

From `WHP_R1.tex` (with general graph states and regularity
theorems placed in `PaperLib.Statistics.MultipleTesting.Graphical`):
- Section 4 (`\label{graphs}`, lines 305–320): `Statistics.TestingGraph`,
  `Statistics.IsRegularTestingGraph`, `Statistics.weightedLocalLevel`,
  `Statistics.weightedTransition`, `Statistics.weightedGraphOn`, `Statistics.initialWeightedGraph`,
  `Statistics.isRegularTestingGraph_weightedGraphOn`,
  `Statistics.isRegularTestingGraph_initialWeightedGraph`.
- Graphical Algorithms box (lines 322–350): `Statistics.graphicalUpdateLocLevel`,
  `Statistics.graphicalUpdateTrans`, `Statistics.graphicalStepUpdate`,
  `Statistics.isRegularTestingGraph_graphicalStepUpdate`, `graphicalRunAux`,
  `graphicalRejectSetWithPerm`, `graphicalWhpRejectSet`, `graphicalWapRejectSet`.
- Section 10.3 (Proof of Proposition 4.1, lines 809–896): `tailActiveNat`,
  `minElemIn_tailActiveNat`, `weightedLocalLevel_tailActiveNat`,
  `Statistics.graphicalUpdateLocLevel_weightedGraphOn`,
  `Statistics.graphicalUpdateTrans_weightedGraphOn`,
  `Statistics.graphicalStepUpdate_weightedGraphOn`,
  `graphicalRunAux_weightedGraphOn_tailActiveNat`.
- Proposition 4.1 (`\label{eqgraphs}`, lines 356–361):
  `graphicalRejectSetWithPerm_eq_wapRejectSetWithPerm`,
  `graphicalRejectSetWithPerm_eq_whpRejectSetWithPerm`,
  `graphicalWhpRejectSet_eq_whpRejectSet`, `graphicalWapRejectSet_eq_wapRejectSet`.
- Example 4.1 (`\label{ex3}`, lines 373–405) and Figures 1–2 (`\label{fig:wapex3}`,
  `\label{fig:whpex3}`): `ex3Weight`, `ex3Alpha`, `ex3PValue`,
  `isRegularTestingGraph_ex3_initial`, `ex3_initial_locLevel`, `ex3_initial_trans`,
  `ex3WhpStage1`, `isRegularTestingGraph_ex3WhpStage1`, `ex3_whp_stage1`, `ex3WhpStage2`,
  `isRegularTestingGraph_ex3WhpStage2`, `ex3_whp_stage2`, `ex3_wapRejectSet_eq_empty`,
  `ex3_graphicalWapRejectSet_eq_empty`, `ex3_whpRejectSet_eq`,
  `ex3_graphicalWhpRejectSet_eq`.
-/

namespace Papers.arxiv_2604_20016

public section

open scoped Finset

variable {m : ℕ}

/-! ### Graphical Step-Down Algorithms and Rank-Tail Characterization -/

/-- Recursive execution of the graphical step-down algorithm with explicit recursion fuel,
repeatedly selecting the active hypothesis of minimum $\sigma$-rank and updating the testing graph
upon rejection. -/
noncomputable def graphicalRunAux :
    ℕ → (Fin m → ℝ) → Equiv.Perm (Fin m) → Statistics.TestingGraph (Fin m) → Finset (Fin m)
  | 0, _, _, _ => ∅
  | fuel + 1, p, σ, st => by
      classical
      exact if hI : st.active.Nonempty then
        let j := minElemIn σ st.active hI
        if p j ≤ st.locLevel j then
          insert j (graphicalRunAux fuel p σ (Statistics.graphicalStepUpdate st j))
        else
          ∅
      else
        ∅

@[simp]
theorem graphicalRunAux_zero (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (st : Statistics.TestingGraph (Fin m)) :
    graphicalRunAux 0 p σ st = ∅ := by
  unfold graphicalRunAux; rfl

theorem graphicalRunAux_succ_of_pos (fuel : ℕ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (st : Statistics.TestingGraph (Fin m)) (hI : st.active.Nonempty)
    (hp : p (minElemIn σ st.active hI) ≤ st.locLevel (minElemIn σ st.active hI)) :
    graphicalRunAux (fuel + 1) p σ st =
      insert (minElemIn σ st.active hI)
        (graphicalRunAux fuel p σ
          (Statistics.graphicalStepUpdate st (minElemIn σ st.active hI))) := by
  classical
  rw [graphicalRunAux]
  dsimp only
  split_ifs
  rfl

theorem graphicalRunAux_succ_of_neg (fuel : ℕ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (st : Statistics.TestingGraph (Fin m)) (hI : st.active.Nonempty)
    (hp : ¬ p (minElemIn σ st.active hI) ≤ st.locLevel (minElemIn σ st.active hI)) :
    graphicalRunAux (fuel + 1) p σ st = ∅ := by
  classical
  rw [graphicalRunAux]
  dsimp only
  split_ifs
  rfl

theorem graphicalRunAux_succ_of_not_nonempty (fuel : ℕ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (st : Statistics.TestingGraph (Fin m)) (hI : ¬ st.active.Nonempty) :
    graphicalRunAux (fuel + 1) p σ st = ∅ := by
  classical
  rw [graphicalRunAux]
  dsimp only
  split_ifs
  rfl

/-- The rejection set produced by the graphical step-down algorithm initialized at
`Statistics.initialWeightedGraph w α` under ordering permutation $\sigma$. -/
noncomputable def graphicalRejectSetWithPerm (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  graphicalRunAux m p σ (Statistics.initialWeightedGraph w α)

theorem graphicalRejectSetWithPerm_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    graphicalRejectSetWithPerm w α p σ =
      graphicalRunAux m p σ (Statistics.initialWeightedGraph w α) := by
  unfold graphicalRejectSetWithPerm; rfl

/-- The graphical weighted Holm rejection set, executing the graphical step-down algorithm
using the weighted $p$-value ordering `weightedSort w p`. -/
noncomputable def graphicalWhpRejectSet (w : Fin m → ℝ) (α : ℝ)
    (p : Fin m → ℝ) : Finset (Fin m) :=
  graphicalRejectSetWithPerm w α p (weightedSort w p)

theorem graphicalWhpRejectSet_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    graphicalWhpRejectSet w α p =
      graphicalRejectSetWithPerm w α p (weightedSort w p) := by
  unfold graphicalWhpRejectSet; rfl

/-- The graphical weighted alternative Holm rejection set, executing the graphical step-down
algorithm using the raw $p$-value ordering `rawSort p`. -/
noncomputable def graphicalWapRejectSet (w : Fin m → ℝ) (α : ℝ)
    (p : Fin m → ℝ) : Finset (Fin m) :=
  graphicalRejectSetWithPerm w α p (rawSort p)

theorem graphicalWapRejectSet_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    graphicalWapRejectSet w α p =
      graphicalRejectSetWithPerm w α p (rawSort p) := by
  unfold graphicalWapRejectSet; rfl

/-- The active hypothesis set $I_k = \{\sigma(r) : r \ge k\}$ remaining after the first $k$ ranks
along $\sigma$ have been rejected. -/
def tailActiveNat (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun r : Fin m ↦ k ≤ (r : ℕ)).image σ

theorem tailActiveNat_def (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    tailActiveNat σ k = (Finset.univ.filter fun r : Fin m ↦ k ≤ (r : ℕ)).image σ := by
  unfold tailActiveNat; rfl

@[simp]
theorem tailActiveNat_zero (σ : Equiv.Perm (Fin m)) :
    tailActiveNat σ 0 = Finset.univ := by
  ext x
  simp only [tailActiveNat_def, Nat.zero_le, Finset.filter_true, Finset.mem_image,
    Finset.mem_univ, true_and, iff_true]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

theorem tailActiveNat_of_ge {σ : Equiv.Perm (Fin m)} {k : ℕ} (hk : m ≤ k) :
    tailActiveNat σ k = ∅ := by
  ext x
  simp only [tailActiveNat_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro r hr
  exact absurd (lt_of_lt_of_le r.isLt hk) (not_lt.mpr hr)

theorem tailActiveNat_eq_image_Ici (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    tailActiveNat σ k = (Finset.Ici (⟨k, hk⟩ : Fin m)).image σ := by
  ext x
  simp [tailActiveNat_def, Fin.le_iff_val_le_val]

theorem tailActiveNat_eq_upperRankSet (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    tailActiveNat σ k = upperRankSet σ ⟨k, hk⟩ := by
  rw [tailActiveNat_eq_image_Ici σ hk, upperRankSet_def]

theorem tailActiveNat_nonempty (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    (tailActiveNat σ k).Nonempty := by
  rw [tailActiveNat_eq_upperRankSet σ hk]
  exact upperRankSet_nonempty σ ⟨k, hk⟩

theorem minElemIn_tailActiveNat (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    minElemIn σ (tailActiveNat σ k) (tailActiveNat_nonempty σ hk) = σ ⟨k, hk⟩ := by
  rw [minElemIn_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine minRankIn_le_of_apply_mem σ _ _ ?_
    rw [tailActiveNat_eq_upperRankSet σ hk]
    exact self_mem_upperRankSet σ ⟨k, hk⟩
  · have hmem :
        minElemIn σ (tailActiveNat σ k) (tailActiveNat_nonempty σ hk) ∈
          upperRankSet σ ⟨k, hk⟩ := by
      rw [← tailActiveNat_eq_upperRankSet σ hk]
      exact minElemIn_mem σ (tailActiveNat σ k) (tailActiveNat_nonempty σ hk)
    rwa [mem_upperRankSet_iff, symm_minElemIn] at hmem

theorem tailActiveNat_erase (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    (tailActiveNat σ k).erase (σ ⟨k, hk⟩) = tailActiveNat σ (k + 1) := by
  classical
  ext x
  simp only [tailActiveNat_def, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, r, hr, rfl⟩
    refine ⟨r, ?_, rfl⟩
    have hrne : (r : ℕ) ≠ k := by
      intro hval
      apply hne
      congr
      exact Fin.ext hval
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, r, by omega, rfl⟩
    intro hEq
    have hrEq : r = ⟨k, hk⟩ := σ.injective hEq
    have : (r : ℕ) = k := congrArg Fin.val hrEq
    omega

theorem sum_tailActiveNat_eq_tailWeightSum (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m) :
    ∑ r ∈ tailActiveNat σ k, w r = tailWeightSum w σ ⟨k, hk⟩ := by
  rw [tailActiveNat_eq_upperRankSet σ hk, sum_upperRankSet_eq_tailWeightSum]

theorem weightedLocalLevel_tailActiveNat (w : Fin m → ℝ) (α : ℝ) (σ : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m) :
    Statistics.weightedLocalLevel w α (tailActiveNat σ k) (σ ⟨k, hk⟩) =
      wapCriticalValue w α σ ⟨k, hk⟩ := by
  have hmem : σ ⟨k, hk⟩ ∈ tailActiveNat σ k := by
    rw [tailActiveNat_eq_upperRankSet σ hk]
    exact self_mem_upperRankSet σ ⟨k, hk⟩
  rw [Statistics.weightedLocalLevel_of_mem w α hmem, sum_tailActiveNat_eq_tailWeightSum w σ hk,
    wapCriticalValue_apply]

/-! ### Equivalence of Graphical Procedures with WHP and WAP -/

/-- Inductive characterization of `graphicalRunAux` starting from rank $k$ on the canonical
weighted Bonferroni graph `Statistics.weightedGraphOn w α (tailActiveNat σ k)`. -/
theorem graphicalRunAux_weightedGraphOn_tailActiveNat {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ∀ (n k : ℕ), k + n = m →
      graphicalRunAux n p σ (Statistics.weightedGraphOn w α (tailActiveNat σ k)) =
        Finset.univ.filter fun h : Fin m ↦
          k ≤ (σ.symm h : ℕ) ∧
          ∀ j : Fin m, k ≤ (j : ℕ) → j ≤ σ.symm h →
            p (σ j) ≤ wapCriticalValue w α σ j
  | 0, k, hkn => by
      classical
      have hk : k = m := by omega
      subst hk
      simp only [graphicalRunAux_zero]
      ext h
      simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and, false_iff,
        not_and]
      intro hle
      exact absurd hle (not_le.mpr (σ.symm h).isLt)
  | n + 1, k, hkn => by
      classical
      have hk : k < m := by omega
      have hne : (tailActiveNat σ k).Nonempty := tailActiveNat_nonempty σ hk
      have hsel : minElemIn σ (tailActiveNat σ k) hne = σ ⟨k, hk⟩ :=
        minElemIn_tailActiveNat σ hk
      have hmem : σ ⟨k, hk⟩ ∈ tailActiveNat σ k := by
        rw [← hsel]
        exact minElemIn_mem σ (tailActiveNat σ k) hne
      have hloc :
          (Statistics.weightedGraphOn w α (tailActiveNat σ k)).locLevel (σ ⟨k, hk⟩) =
            wapCriticalValue w α σ ⟨k, hk⟩ :=
        weightedLocalLevel_tailActiveNat w α σ hk
      have hstep :
          Statistics.graphicalStepUpdate
              (Statistics.weightedGraphOn w α (tailActiveNat σ k)) (σ ⟨k, hk⟩) =
            Statistics.weightedGraphOn w α (tailActiveNat σ (k + 1)) := by
        rw [Statistics.graphicalStepUpdate_weightedGraphOn hw α hmem, tailActiveNat_erase σ hk]
      have ih :=
        graphicalRunAux_weightedGraphOn_tailActiveNat hw α p σ n (k + 1) (by omega)
      by_cases hp : p (σ ⟨k, hk⟩) ≤ wapCriticalValue w α σ ⟨k, hk⟩
      · have hp' :
            p (minElemIn σ
                (Statistics.weightedGraphOn w α (tailActiveNat σ k)).active hne) ≤
              (Statistics.weightedGraphOn w α (tailActiveNat σ k)).locLevel
                (minElemIn σ
                  (Statistics.weightedGraphOn w α (tailActiveNat σ k)).active hne) := by
          simpa only [Statistics.weightedGraphOn_active, hsel, hloc] using hp
        rw [graphicalRunAux_succ_of_pos n p σ
          (Statistics.weightedGraphOn w α (tailActiveNat σ k)) hne hp']
        simp only [Statistics.weightedGraphOn_active, hsel, hstep, ih]
        ext h
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hh : h = σ ⟨k, hk⟩
        · subst hh
          simp only [true_or, Equiv.symm_apply_apply, le_refl, true_and, true_iff]
          intro j hj₁ hj₂
          have hjEq : j = ⟨k, hk⟩ := Fin.ext (le_antisymm hj₂ hj₁)
          subst hjEq
          exact hp
        · simp only [hh, false_or]
          have hval_ne : (σ.symm h : ℕ) ≠ k := by
            intro hval
            apply hh
            have : σ.symm h = ⟨k, hk⟩ := Fin.ext hval
            rw [← this, σ.apply_symm_apply]
          constructor
          · rintro ⟨hle, hall⟩
            refine ⟨by omega, fun j hj₁ hj₂ ↦ ?_⟩
            by_cases hjk : (j : ℕ) = k
            · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
              subst hjEq
              exact hp
            · exact hall j (by omega) hj₂
          · rintro ⟨hle, hall⟩
            refine ⟨by omega, fun j hj₁ hj₂ ↦ hall j (by omega) hj₂⟩
      · have hp' :
            ¬ p (minElemIn σ
                (Statistics.weightedGraphOn w α (tailActiveNat σ k)).active hne) ≤
              (Statistics.weightedGraphOn w α (tailActiveNat σ k)).locLevel
                (minElemIn σ
                  (Statistics.weightedGraphOn w α (tailActiveNat σ k)).active hne) := by
          simpa only [Statistics.weightedGraphOn_active, hsel, hloc] using hp
        rw [graphicalRunAux_succ_of_neg n p σ
          (Statistics.weightedGraphOn w α (tailActiveNat σ k)) hne hp']
        ext h
        simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and,
          false_iff, not_and]
        intro hle hall
        exact hp (hall ⟨k, hk⟩ le_rfl hle)

/-- For positive weights $w_i > 0$, the graphical step-down algorithm under any ordering
permutation $\sigma$ yields the exact same rejection set as `wapRejectSetWithPerm w α p σ`. -/
theorem graphicalRejectSetWithPerm_eq_wapRejectSetWithPerm {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    graphicalRejectSetWithPerm w α p σ = wapRejectSetWithPerm w α p σ := by
  classical
  rw [graphicalRejectSetWithPerm_def, Statistics.initialWeightedGraph_def, ← tailActiveNat_zero σ]
  rw [graphicalRunAux_weightedGraphOn_tailActiveNat hw α p σ m 0 (Nat.zero_add m)]
  ext h
  simp [mem_wapRejectSetWithPerm_iff]

/-- For positive weights $w_i > 0$, the graphical step-down algorithm under any ordering
permutation $\sigma$ yields the exact same rejection set as `whpRejectSetWithPerm w α p σ`. -/
theorem graphicalRejectSetWithPerm_eq_whpRejectSetWithPerm {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    graphicalRejectSetWithPerm w α p σ = whpRejectSetWithPerm w α p σ := by
  rw [graphicalRejectSetWithPerm_eq_wapRejectSetWithPerm hw α p σ,
    whpRejectSetWithPerm_eq_wapRejectSetWithPerm hw α p σ]

/-- For positive weights $w_i > 0$, the graphical WHP algorithm is equivalent to Holm's Weighted
Holm Procedure (`whpRejectSet`), yielding identical rejection decisions for every configuration of
$p$-values. -/
theorem graphicalWhpRejectSet_eq_whpRejectSet {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (p : Fin m → ℝ) :
    graphicalWhpRejectSet w α p = whpRejectSet w α p := by
  rw [graphicalWhpRejectSet_def,
    graphicalRejectSetWithPerm_eq_whpRejectSetWithPerm hw α p (weightedSort w p), whpRejectSet_def]

/-- For positive weights $w_i > 0$, the graphical WAP algorithm is equivalent to Benjamini and
Hochberg's Weighted Alternative Holm Procedure (`wapRejectSet`), yielding identical rejection
decisions for every configuration of $p$-values. -/
theorem graphicalWapRejectSet_eq_wapRejectSet {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (α : ℝ) (p : Fin m → ℝ) :
    graphicalWapRejectSet w α p = wapRejectSet w α p := by
  rw [graphicalWapRejectSet_def,
    graphicalRejectSetWithPerm_eq_wapRejectSetWithPerm hw α p (rawSort p), wapRejectSet_def]

/-! ### Three-Hypothesis Example and Stage-by-Stage Verification -/

/-- Hypothesis weights $w = (1, 2, 3)$ in the three-hypothesis graphical test case. -/
def ex3Weight : Fin 3 → ℝ := ![1, 2, 3]

theorem ex3Weight_def : ex3Weight = ![1, 2, 3] := by
  unfold ex3Weight; rfl

/-- Global significance level $\alpha = 0.05$ in the three-hypothesis graphical test case. -/
noncomputable def ex3Alpha : ℝ := 5 / 100

theorem ex3Alpha_def : ex3Alpha = 5 / 100 := by
  unfold ex3Alpha; rfl

/-- Raw $p$-values $p = (0.01, 0.014, 0.3)$ in the three-hypothesis graphical test case. -/
noncomputable def ex3PValue : Fin 3 → ℝ := ![1 / 100, 14 / 1000, 3 / 10]

theorem ex3PValue_def : ex3PValue = ![1 / 100, 14 / 1000, 3 / 10] := by
  unfold ex3PValue; rfl

theorem ex3Weight_pos (i : Fin 3) : 0 < ex3Weight i := by
  fin_cases i <;> norm_num [ex3Weight_def]

/-- Weighted $p$-values $\tilde{p} = (0.01, 0.007, 0.1)$ in the three-hypothesis graphical test
case. -/
theorem ex3_weightedPValue :
    weightedPValue ex3Weight ex3PValue 0 = 1 / 100 ∧
    weightedPValue ex3Weight ex3PValue 1 = 7 / 1000 ∧
    weightedPValue ex3Weight ex3PValue 2 = 1 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [weightedPValue_apply, ex3Weight_def, ex3PValue_def]

/-- The initial weighted Bonferroni graph `Statistics.initialWeightedGraph ex3Weight ex3Alpha`
is a regular testing graph at level `ex3Alpha`. -/
theorem isRegularTestingGraph_ex3_initial :
    Statistics.IsRegularTestingGraph ex3Alpha
      (Statistics.initialWeightedGraph ex3Weight ex3Alpha) :=
  Statistics.isRegularTestingGraph_initialWeightedGraph (fun i ↦ (ex3Weight_pos i).le)
    (by rw [ex3Alpha_def]; norm_num)

/-- Initial local significance levels $\boldsymbol{\alpha} = (1/120, 1/60, 1/40)$ in the
three-hypothesis graphical test case. -/
theorem ex3_initial_locLevel :
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).locLevel 0 = 1 / 120 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).locLevel 1 = 1 / 60 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).locLevel 2 = 1 / 40 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Statistics.initialWeightedGraph_locLevel,
        Statistics.weightedLocalLevel_of_mem _ _ (Finset.mem_univ _), Fin.sum_univ_three]
      norm_num [ex3Weight_def, ex3Alpha_def]

/-- Initial transition weights $g_{12} = 2/5$, $g_{13} = 3/5$, $g_{21} = 1/4$, $g_{23} = 3/4$,
$g_{31} = 1/3$, $g_{32} = 2/3$ in the three-hypothesis graphical test case. -/
theorem ex3_initial_trans :
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 0 1 = 2 / 5 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 0 2 = 3 / 5 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 1 0 = 1 / 4 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 1 2 = 3 / 4 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 2 0 = 1 / 3 ∧
    (Statistics.initialWeightedGraph ex3Weight ex3Alpha).trans 2 1 = 2 / 3 := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he0]
    norm_num [ex3Weight_def]
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he0]
    norm_num [ex3Weight_def]
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he1]
    norm_num [ex3Weight_def]
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he1]
    norm_num [ex3Weight_def]
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he2]
    norm_num [ex3Weight_def]
  · rw [Statistics.initialWeightedGraph_trans,
      Statistics.weightedTransition_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
      he2]
    norm_num [ex3Weight_def]

/-- First-stage updated WHP testing graph after rejecting hypothesis $H_2$ (`1 : Fin 3`). -/
noncomputable def ex3WhpStage1 : Statistics.TestingGraph (Fin 3) :=
  Statistics.graphicalStepUpdate (Statistics.initialWeightedGraph ex3Weight ex3Alpha) 1

theorem ex3WhpStage1_def :
    ex3WhpStage1 =
      Statistics.graphicalStepUpdate (Statistics.initialWeightedGraph ex3Weight ex3Alpha) 1 := by
  unfold ex3WhpStage1; rfl

/-- Regularity is preserved at the first-stage updated WHP testing graph `ex3WhpStage1`. -/
theorem isRegularTestingGraph_ex3WhpStage1 :
    Statistics.IsRegularTestingGraph ex3Alpha ex3WhpStage1 := by
  rw [ex3WhpStage1_def]
  refine Statistics.isRegularTestingGraph_graphicalStepUpdate
    isRegularTestingGraph_ex3_initial ?_
  rw [Statistics.initialWeightedGraph_active]
  exact Finset.mem_univ _

/-- First-stage WHP active set `{0, 2}`, local significance levels $\alpha_1 = 1/80$ and
$\alpha_3 = 3/80$, and transition weights $g_{13} = g_{31} = 1$. -/
theorem ex3_whp_stage1 :
    ex3WhpStage1.active = ({0, 2} : Finset (Fin 3)) ∧
    ex3WhpStage1.locLevel 0 = 1 / 80 ∧
    ex3WhpStage1.locLevel 2 = 3 / 80 ∧
    ex3WhpStage1.trans 0 2 = 1 ∧
    ex3WhpStage1.trans 2 0 = 1 := by
  have h012 := ex3_initial_locLevel
  have htr := ex3_initial_trans
  have hact_er :
      (Statistics.initialWeightedGraph ex3Weight ex3Alpha).active.erase 1 = {0, 2} := by
    rw [Statistics.initialWeightedGraph_active]
    decide
  have hact : ex3WhpStage1.active = ({0, 2} : Finset (Fin 3)) := by
    rw [ex3WhpStage1_def, Statistics.graphicalStepUpdate_active, hact_er]
  have h0 :
      (0 : Fin 3) ∈ (Statistics.initialWeightedGraph ex3Weight ex3Alpha).active.erase 1 := by
    rw [hact_er]
    decide
  have h2 :
      (2 : Fin 3) ∈ (Statistics.initialWeightedGraph ex3Weight ex3Alpha).active.erase 1 := by
    rw [hact_er]
    decide
  refine ⟨hact, ?_, ?_, ?_, ?_⟩
  · rw [ex3WhpStage1_def, Statistics.graphicalStepUpdate_locLevel,
      Statistics.graphicalUpdateLocLevel_of_mem _ h0, h012.1, h012.2.1, htr.2.2.1]
    norm_num
  · rw [ex3WhpStage1_def, Statistics.graphicalStepUpdate_locLevel,
      Statistics.graphicalUpdateLocLevel_of_mem _ h2, h012.2.2, h012.2.1, htr.2.2.2.1]
    norm_num
  · rw [ex3WhpStage1_def, Statistics.graphicalStepUpdate_trans,
      Statistics.graphicalUpdateTrans_of_mem _ h0 h2 (by decide),
      htr.2.1, htr.1, htr.2.2.2.1, htr.2.2.1]
    norm_num
  · rw [ex3WhpStage1_def, Statistics.graphicalStepUpdate_trans,
      Statistics.graphicalUpdateTrans_of_mem _ h2 h0 (by decide),
      htr.2.2.2.2.1, htr.2.2.2.2.2, htr.2.2.1, htr.2.2.2.1]
    norm_num

/-- Second-stage updated WHP testing graph after subsequently rejecting hypothesis $H_1$
(`0 : Fin 3`). -/
noncomputable def ex3WhpStage2 : Statistics.TestingGraph (Fin 3) :=
  Statistics.graphicalStepUpdate ex3WhpStage1 0

theorem ex3WhpStage2_def :
    ex3WhpStage2 = Statistics.graphicalStepUpdate ex3WhpStage1 0 := by
  unfold ex3WhpStage2; rfl

/-- Regularity is preserved at the second-stage updated WHP testing graph `ex3WhpStage2`. -/
theorem isRegularTestingGraph_ex3WhpStage2 :
    Statistics.IsRegularTestingGraph ex3Alpha ex3WhpStage2 := by
  rw [ex3WhpStage2_def]
  refine Statistics.isRegularTestingGraph_graphicalStepUpdate
    isRegularTestingGraph_ex3WhpStage1 ?_
  rw [ex3_whp_stage1.1]
  decide

/-- Second-stage WHP active set `{2}` and local significance level $\alpha_3 = 1/20 = 0.05$. -/
theorem ex3_whp_stage2 :
    ex3WhpStage2.active = ({2} : Finset (Fin 3)) ∧
    ex3WhpStage2.locLevel 2 = 1 / 20 := by
  have hst1 := ex3_whp_stage1
  have hact_er : ex3WhpStage1.active.erase 0 = {2} := by
    rw [hst1.1]
    decide
  have hact : ex3WhpStage2.active = ({2} : Finset (Fin 3)) := by
    rw [ex3WhpStage2_def, Statistics.graphicalStepUpdate_active, hact_er]
  have h2 : (2 : Fin 3) ∈ ex3WhpStage1.active.erase 0 := by
    rw [hact_er]
    simp
  refine ⟨hact, ?_⟩
  rw [ex3WhpStage2_def, Statistics.graphicalStepUpdate_locLevel,
    Statistics.graphicalUpdateLocLevel_of_mem _ h2, hst1.2.1, hst1.2.2.1, hst1.2.2.2.1]
  norm_num

/-- In the three-hypothesis test case, WAP rejects no hypotheses (`wapRejectSet = ∅`). -/
theorem ex3_wapRejectSet_eq_empty :
    wapRejectSet ex3Weight ex3Alpha ex3PValue = ∅ := by
  have hsort : rawSort ex3PValue = Equiv.refl (Fin 3) := by
    symm
    refine eq_rawSort_of_monotone_of_injective ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | contradiction | norm_num [ex3PValue_def]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (norm_num [ex3PValue_def] at hij)
  rw [wapRejectSet_def, hsort]
  ext i
  simp only [mem_wapRejectSetWithPerm_iff, Equiv.refl_symm, Equiv.refl_apply,
    Finset.notMem_empty, iff_false, not_forall]
  refine ⟨0, Fin.zero_le i, ?_⟩
  have hsum : tailWeightSum ex3Weight (Equiv.refl (Fin 3)) 0 = 6 := by
    rw [tailWeightSum_zero_eq_sum _ _ 0 Fin.zero_le, Fin.sum_univ_three]
    norm_num [ex3Weight_def]
  rw [wapCriticalValue_apply, hsum]
  norm_num [ex3PValue_def, ex3Weight_def, ex3Alpha_def]

/-- In the three-hypothesis test case, the graphical WAP algorithm rejects no hypotheses. -/
theorem ex3_graphicalWapRejectSet_eq_empty :
    graphicalWapRejectSet ex3Weight ex3Alpha ex3PValue = ∅ := by
  rw [graphicalWapRejectSet_eq_wapRejectSet ex3Weight_pos, ex3_wapRejectSet_eq_empty]

/-- In the three-hypothesis test case, WHP rejects $H_1$ and $H_2$ (`{0, 1}`). -/
theorem ex3_whpRejectSet_eq :
    whpRejectSet ex3Weight ex3Alpha ex3PValue = ({0, 1} : Finset (Fin 3)) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hwp := ex3_weightedPValue
  have hw0 : weightedPValue ex3Weight ex3PValue (σ 0) = 7 / 1000 := by
    rw [hσ0, hwp.2.1]
  have hw1 : weightedPValue ex3Weight ex3PValue (σ 1) = 1 / 100 := by
    rw [hσ1, hwp.1]
  have hw2 : weightedPValue ex3Weight ex3PValue (σ 2) = 1 / 10 := by
    rw [hσ2, hwp.2.2]
  have hmono : Monotone (weightedPValue ex3Weight ex3PValue ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact le_rfl
    · rw [hw0, hw1]; norm_num
    · rw [hw0, hw2]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
    · rw [hw1, hw2]; norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [← whpRejectSetWithPerm_eq_whpRejectSet ex3Weight_pos
    (by rw [ex3Alpha_def]; norm_num) ex3PValue hmono]
  have hcrit0 : whpCriticalValue ex3Weight ex3Alpha σ 0 = 1 / 120 := by
    have hsum : tailWeightSum ex3Weight σ 0 = 6 := by
      rw [tailWeightSum_zero_eq_sum _ _ 0 Fin.zero_le, Fin.sum_univ_three]
      norm_num [ex3Weight_def]
    rw [whpCriticalValue_apply, hsum]
    norm_num [ex3Alpha_def]
  have hIci1 : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have hcrit1 : whpCriticalValue ex3Weight ex3Alpha σ 1 = 1 / 80 := by
    rw [whpCriticalValue_apply, tailWeightSum_apply, hIci1]
    simp [hσ1, hσ2, ex3Weight_def, ex3Alpha_def]
    norm_num
  have hIci2 : Finset.Ici (2 : Fin 3) = {2} := by decide
  have hcrit2 : whpCriticalValue ex3Weight ex3Alpha σ 2 = 1 / 60 := by
    rw [whpCriticalValue_apply, tailWeightSum_apply, hIci2]
    simp [hσ2, ex3Weight_def, ex3Alpha_def]
    norm_num
  ext i
  rw [mem_whpRejectSetWithPerm_iff]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hsymm : σ.symm 0 = 1 := by decide
    rw [hsymm]
    have hmem0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
    simp only [hmem0, iff_true]
    intro j hj
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · rw [hw0, hcrit0]; norm_num
    · rw [hw1, hcrit1]; norm_num
    · exact absurd hj (by decide)
  · have hsymm : σ.symm 1 = 0 := by decide
    rw [hsymm]
    have hmem1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
    simp only [hmem1, iff_true]
    intro j hj
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · rw [hw0, hcrit0]; norm_num
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · have hsymm : σ.symm 2 = 2 := by decide
    rw [hsymm]
    have hnot : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    simp only [hnot, iff_false, not_forall]
    refine ⟨2, le_rfl, ?_⟩
    rw [hw2, hcrit2]
    norm_num

/-- In the three-hypothesis test case, the graphical WHP algorithm rejects $H_1$ and $H_2$
(`{0, 1}`). -/
theorem ex3_graphicalWhpRejectSet_eq :
    graphicalWhpRejectSet ex3Weight ex3Alpha ex3PValue = ({0, 1} : Finset (Fin 3)) := by
  rw [graphicalWhpRejectSet_eq_whpRejectSet ex3Weight_pos, ex3_whpRejectSet_eq]

end

end Papers.arxiv_2604_20016
