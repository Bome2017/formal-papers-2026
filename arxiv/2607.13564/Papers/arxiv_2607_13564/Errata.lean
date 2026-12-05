module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_13564.HierarchicalModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies, Counterexamples, and Repaired Theorems

Formal counterexamples and repaired theorems for four statement discrepancies identified in
Cerqueti and Ventura, *"Manipulation testing based on Benford's Law for discrete scores"*
(`arXiv:2607.13564v1`, compiled source `main_V9.tex`):

1. **Erratum 1 (`main_V9.tex` lines 236--261, Eq. `\eqref{eq:Btilde}` & `\eqref{R_n}`)**:
   `\eqref{eq:Btilde}` and `\eqref{R_n}` multiply each bin indicator $\mathbf{1}(r_k \in [a, b))$
   by the raw score value $r_k$ instead of counting unit observations. Even on positive scores this
   disagrees with empirical bin frequencies ($1/4 \ne 1/2$ on $r = (1, 3)$), and on mixed-sign
   samples below $C = 1$ (e.g. $r = (-3, 1/2, 1/2)$) it yields negative denominator $R_1 = -2$,
   producing bin weights $-1/2 < 0$ and $3/2 > 1$ that violate `IsProbDist`. Unit-count histograms
   `rightSideBinShares` and `leftSideBinShares` always satisfy `IsProbDist`.
2. **Erratum 2 (`main_V9.tex` lines 350--355, Section 4.1)**:
   The normalized thresholds $\tilde{X}_j^{(-)} = (C - X_j^{(-)}) / \Gamma$ and
   $\tilde{X}_j^{(+)} = (X_j^{(+)} - C) / \Gamma$ are cumulative rescaled distances rather than
   discrete probability masses: for any ordered threshold grids around $C$, at least one side
   (and both when symmetric) satisfies $\sum_{j=1}^9 \tilde{X}_j^{(\pm)} > 1$ (equal to $5$ for
   uniform spacing). Their first differences $\Delta \tilde{X}_j^{(\pm)}$ form valid nonnegative
   increments summing to $1$ on the $\Gamma$-attaining side.
3. **Erratum 3 (`main_V9.tex` lines 381--390, Eq. `\eqref{eq:prop-}` & `\eqref{eq:propgamma1}`)**:
   (a) Line 386 writes the right endpoint of the $j$-th left reflected interval ($j = 2, \dots, 9$)
   as $Y_{j-1}^{(+)} > C$ instead of $Y_{j-1}^{(-)} < C$, creating overlapping intervals straddling
   $C$ whose normalized weights sum strictly above $9$ on `symmetricBenfordEighteenDist`.
   (b) Normalizing `\eqref{eq:prop+}` and `\eqref{eq:prop-}` by the full half-line mass $\gamma_1$
   from `\eqref{eq:propgamma1}` instead of the bounded window mass on $[C, Y_9^{(+)})$ /
   $[Y_9^{(-)}, C)$ yields total mass strictly less than $1$ whenever any probability mass lies
   outside $[Y_9^{(-)}, Y_9^{(+)})$.
4. **Erratum 4 (`main_V9.tex` lines 268--272 Eq. `\eqref{nstar}` & lines 143, 150--165 Eq.
   `\eqref{eq:prop1}`--`\eqref{eq:propgamma1}`)**:
   (a) `\eqref{nstar}` tests $\mathrm{MAD}_{n-1}^{(\pm)} < \alpha$ for $n = 1, \dots, N$,
   referencing uninitialized $n = 0$ and shifting the selected index upward by $1$ ($4 \mapsto 5$
   on Table `\ref{tab:BW1}` and $6 \mapsto 7$ on Table `\ref{tab:BW3}`).
   (b) `\eqref{eq:propgamma1}` splits at $\{x \le C\}$ vs $\{x > C\}$ while `\eqref{eq:prop1}`
   partitions $(-\infty, C)$ vs $[C, +\infty)$, creating an exact $f(C)$ mass mismatch whenever
   an atom $f(C) > 0$ sits at the cutoff.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2607_13564

/-! ### Erratum 1: Score-Weighted vs Unit-Count Empirical Histograms (`\eqref{eq:Btilde}`) -/

section ErratumOne

/-- Literal score-weighted bin share from `\eqref{eq:Btilde}` and `\eqref{R_n}`:
$\frac{\sum_k r_k \mathbf{1}(r_k \in [a, b))}{\sum_k r_k \mathbf{1}(r_k \in [w_{\mathrm{lo}},
w_{\mathrm{hi}}))}$. -/
noncomputable def literalScoreWeightedBinShare {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (a b wLo wHi : ℝ) : ℝ :=
  (@Finset.sum ι ℝ _ Finset.univ fun k ↦
    @ite ℝ (a ≤ r k ∧ r k < b) (Classical.propDecidable _) (r k) 0) /
  (@Finset.sum ι ℝ _ Finset.univ fun k ↦
    @ite ℝ (wLo ≤ r k ∧ r k < wHi) (Classical.propDecidable _) (r k) 0)

theorem literalScoreWeightedBinShare_def {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (a b wLo wHi : ℝ) :
    literalScoreWeightedBinShare r a b wLo wHi =
      (@Finset.sum ι ℝ _ Finset.univ fun k ↦
        @ite ℝ (a ≤ r k ∧ r k < b) (Classical.propDecidable _) (r k) 0) /
      (@Finset.sum ι ℝ _ Finset.univ fun k ↦
        @ite ℝ (wLo ≤ r k ∧ r k < wHi) (Classical.propDecidable _) (r k) 0) :=
  rfl

/-- Positive-score counterexample to `\eqref{eq:Btilde}`: on the sample $r = (1, 3)$ over
$[0, 4)$ split at $2$, the empirical fraction of points in $[0, 2)$ is $1/2$, whereas
`\eqref{eq:Btilde}` evaluates to $1 / (1 + 3) = 1/4 \ne 1/2$. -/
theorem erratum1_positive_score_mismatch :
    let r : Fin 2 → ℝ := ![1, 3]
    (DiscreteScoreDist.ofSample r).intervalProb 0 2 /
        (DiscreteScoreDist.ofSample r).intervalProb 0 4 = 1 / 2 ∧
      literalScoreWeightedBinShare r 0 2 0 4 = 1 / 4 ∧
      literalScoreWeightedBinShare r 0 2 0 4 ≠
        (DiscreteScoreDist.ofSample r).intervalProb 0 2 /
          (DiscreteScoreDist.ofSample r).intervalProb 0 4 := by
  intro r
  have h12 : (DiscreteScoreDist.ofSample r).intervalProb 0 2 = 1 / 2 := by
    rw [DiscreteScoreDist.intervalProb_ofSample]
    have hcard : (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ r k ∧ r k < 2).card = 1 := by
      have hfilt :
          (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ r k ∧ r k < 2) = {0} := by
        ext k
        fin_cases k
        · simp [r]
        · simp [r]
          norm_num
      rw [hfilt, Finset.card_singleton]
    rw [hcard]
    norm_num
  have h14 : (DiscreteScoreDist.ofSample r).intervalProb 0 4 = 1 := by
    rw [DiscreteScoreDist.intervalProb_ofSample]
    have hcard : (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ r k ∧ r k < 4).card = 2 := by
      have hfilt :
          (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ r k ∧ r k < 4) = Finset.univ := by
        ext k
        fin_cases k
        · simp [r]
        · simp [r]
          norm_num
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    norm_num
  have hlit : literalScoreWeightedBinShare r 0 2 0 4 = 1 / 4 := by
    rw [literalScoreWeightedBinShare_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [r]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    split_ifs <;> norm_num at *
  refine ⟨by rw [h12, h14]; norm_num, hlit, ?_⟩
  rw [h12, h14, hlit]
  norm_num

/-- Mixed-sign counterexample to `\eqref{eq:Btilde}` and `\eqref{R_n}`: on $r = (-3, 1/2, 1/2)$
below cutoff $C = 1$ partitioned into $[-4, 0)$ and $[0, 1)$, the denominator is $R_1 = -2 < 0$,
yielding bin weights $-1/2 < 0$ and $3/2 > 1$ so any $9$-bin histogram using `\eqref{eq:Btilde}`
fails `IsProbDist`. -/
theorem erratum1_negative_bin_weight_violation :
    let r : Fin 3 → ℝ := ![-3, 1 / 2, 1 / 2]
    literalScoreWeightedBinShare r 0 1 (-4) 1 = -(1 / 2) ∧
      literalScoreWeightedBinShare r (-4) 0 (-4) 1 = 3 / 2 ∧
      ∀ p : Fin 9 → ℝ, p 0 = literalScoreWeightedBinShare r 0 1 (-4) 1 → ¬ IsProbDist p := by
  intro r
  have h01 : literalScoreWeightedBinShare r 0 1 (-4) 1 = -(1 / 2) := by
    rw [literalScoreWeightedBinShare_def, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [r]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    split_ifs <;> norm_num at *
  have hm40 : literalScoreWeightedBinShare r (-4) 0 (-4) 1 = 3 / 2 := by
    rw [literalScoreWeightedBinShare_def, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [r]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    split_ifs <;> norm_num at *
  refine ⟨h01, hm40, fun p hp0 hp ↦ ?_⟩
  have hnn := hp.nonneg 0
  linarith

/-- Repaired Eq. `\eqref{eq:Btilde}`: unit-count empirical bin shares `rightSideBinShares` and
`leftSideBinShares` on `DiscreteScoreDist.ofSample r` are valid probability distributions on
$\mathrm{Fin}\,9$ whenever the thresholds are strictly ordered and the window contains positive
mass. -/
theorem erratum1_repaired_unit_count_isProbDist {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) {C L U : ℝ} {xR xL : Fin 8 → ℝ}
    (hmono : StrictMono (rightGridPoint C xR U))
    (hposR : 0 < (DiscreteScoreDist.ofSample r).intervalProb C U)
    (hanti : StrictAnti (leftGridPoint L xL C))
    (hposL : 0 < (DiscreteScoreDist.ofSample r).intervalProb L C) :
    IsProbDist (rightSideBinShares (DiscreteScoreDist.ofSample r) C U xR) ∧
      IsProbDist (leftSideBinShares (DiscreteScoreDist.ofSample r) L C xL) :=
  ⟨isProbDist_rightSideBinShares _ hmono hposR, isProbDist_leftSideBinShares _ hanti hposL⟩

end ErratumOne

/-! ### Erratum 2: Cumulative Normalized Thresholds vs Probability Masses (Section 4.1) -/

section ErratumTwo

private lemma leftGridPoint_succ_eq {xMinus : Fin 9 → ℝ} {C : ℝ} (j : Fin 9) :
    leftGridPoint (xMinus 8) (Fin.init xMinus) C j.succ = xMinus j := by
  by_cases hj8 : j.1 = 8
  · have hj_eq : j = 8 := Fin.ext hj8
    have hs8 : (Fin.succ (8 : Fin 9) : Fin 10) = 9 := rfl
    rw [hj_eq, hs8, leftGridPoint_last]
  · let j8 : Fin 8 := ⟨j.1, by have := Fin.is_le j; omega⟩
    have hs_eq : j.succ = ⟨j8.1 + 1, by omega⟩ := rfl
    rw [hs_eq, leftGridPoint_mid]
    rfl

private lemma rightGridPoint_succ_eq {xPlus : Fin 9 → ℝ} {C : ℝ} (j : Fin 9) :
    rightGridPoint C (Fin.init xPlus) (xPlus 8) j.succ = xPlus j := by
  by_cases hj8 : j.1 = 8
  · have hj_eq : j = 8 := Fin.ext hj8
    have hs8 : (Fin.succ (8 : Fin 9) : Fin 10) = 9 := rfl
    rw [hj_eq, hs8, rightGridPoint_last]
  · let j8 : Fin 8 := ⟨j.1, by have := Fin.is_le j; omega⟩
    have hs_eq : j.succ = ⟨j8.1 + 1, by omega⟩ := rfl
    rw [hs_eq, rightGridPoint_mid]
    rfl

/-- For any strictly ordered left and right threshold grids around $C$, the rescaled thresholds
$\tilde{X}_j^{(\pm)}$ of Section 4.1 satisfy $\sum_{j=1}^9 \tilde{X}_j^{(\pm)} > 1$ on at least
one side (and on both sides whenever $C - X_9^{(-)} = X_9^{(+)} - C$), refuting the claim that
$\tilde{\mathcal{X}}^{(-)}$ and $\tilde{\mathcal{X}}^{(+)}$ are probability distributions. -/
theorem erratum2_normThresh_not_isProbDist {C : ℝ} {xMinus xPlus : Fin 9 → ℝ}
    (hanti : StrictAnti (leftGridPoint (xMinus 8) (Fin.init xMinus) C))
    (hmono : StrictMono (rightGridPoint C (Fin.init xPlus) (xPlus 8))) :
    let Γ : ℝ := bandwidthScale C (xMinus 8) (xPlus 8)
    0 < Γ ∧
      (1 < ∑ j : Fin 9, normLeftThresh C xMinus Γ j ∨
        1 < ∑ j : Fin 9, normRightThresh C xPlus Γ j) ∧
      (¬ IsProbDist (normLeftThresh C xMinus Γ) ∨
        ¬ IsProbDist (normRightThresh C xPlus Γ)) ∧
      (C - xMinus 8 = xPlus 8 - C →
        ¬ IsProbDist (normLeftThresh C xMinus Γ) ∧
          ¬ IsProbDist (normRightThresh C xPlus Γ)) := by
  intro Γ
  have hΓ_def : Γ = max (C - xMinus 8) (xPlus 8 - C) :=
    bandwidthScale_def C (xMinus 8) (xPlus 8)
  have hxM_lt : ∀ j : Fin 9, xMinus j < C := fun j ↦ by
    rw [← leftGridPoint_succ_eq (xMinus := xMinus) (C := C) j,
      ← leftGridPoint_zero (xMinus 8) (Fin.init xMinus) C]
    exact hanti (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))
  have hxP_gt : ∀ j : Fin 9, C < xPlus j := fun j ↦ by
    rw [← rightGridPoint_zero C (Fin.init xPlus) (xPlus 8),
      ← rightGridPoint_succ_eq (xPlus := xPlus) (C := C) j]
    exact hmono (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))
  have hΓ_pos : 0 < Γ :=
    hΓ_def ▸ (sub_pos.mpr (hxP_gt 8)).trans_le (le_max_right _ _)
  have hsumL_gt : C - xMinus 8 = Γ → 1 < ∑ j : Fin 9, normLeftThresh C xMinus Γ j := by
    intro hΓL
    rw [Fin.sum_univ_castSucc]
    have h8 : normLeftThresh C xMinus Γ (Fin.last 8) = 1 := by
      change normLeftThresh C xMinus Γ 8 = 1
      rw [normLeftThresh_apply, hΓL, div_self hΓ_pos.ne']
    have h0_pos : 0 < normLeftThresh C xMinus Γ (0 : Fin 8).castSucc := by
      rw [normLeftThresh_apply]
      exact div_pos (sub_pos.mpr (hxM_lt _)) hΓ_pos
    have h07_pos : 0 < ∑ j : Fin 8, normLeftThresh C xMinus Γ j.castSucc :=
      h0_pos.trans_le (Finset.single_le_sum
        (f := fun j : Fin 8 ↦ normLeftThresh C xMinus Γ j.castSucc)
        (fun j _ ↦ by
          rw [normLeftThresh_apply]
          exact div_nonneg (sub_nonneg.mpr (hxM_lt _).le) hΓ_pos.le)
        (Finset.mem_univ (0 : Fin 8)))
    rw [h8]
    linarith
  have hsumR_gt : xPlus 8 - C = Γ → 1 < ∑ j : Fin 9, normRightThresh C xPlus Γ j := by
    intro hΓR
    rw [Fin.sum_univ_castSucc]
    have h8 : normRightThresh C xPlus Γ (Fin.last 8) = 1 := by
      change normRightThresh C xPlus Γ 8 = 1
      rw [normRightThresh_apply, hΓR, div_self hΓ_pos.ne']
    have h0_pos : 0 < normRightThresh C xPlus Γ (0 : Fin 8).castSucc := by
      rw [normRightThresh_apply]
      exact div_pos (sub_pos.mpr (hxP_gt _)) hΓ_pos
    have h07_pos : 0 < ∑ j : Fin 8, normRightThresh C xPlus Γ j.castSucc :=
      h0_pos.trans_le (Finset.single_le_sum
        (f := fun j : Fin 8 ↦ normRightThresh C xPlus Γ j.castSucc)
        (fun j _ ↦ by
          rw [normRightThresh_apply]
          exact div_nonneg (sub_nonneg.mpr (hxP_gt _).le) hΓ_pos.le)
        (Finset.mem_univ (0 : Fin 8)))
    rw [h8]
    linarith
  have hdisj_sum :
      1 < ∑ j : Fin 9, normLeftThresh C xMinus Γ j ∨
        1 < ∑ j : Fin 9, normRightThresh C xPlus Γ j := by
    rcases le_total (C - xMinus 8) (xPlus 8 - C) with hle | hle
    · exact Or.inr (hsumR_gt (by rw [hΓ_def, max_eq_right hle]))
    · exact Or.inl (hsumL_gt (by rw [hΓ_def, max_eq_left hle]))
  have hdisj_prob :
      ¬ IsProbDist (normLeftThresh C xMinus Γ) ∨
        ¬ IsProbDist (normRightThresh C xPlus Γ) :=
    hdisj_sum.imp (fun h hp ↦ by linarith [hp.sum_eq_one])
      (fun h hp ↦ by linarith [hp.sum_eq_one])
  refine ⟨hΓ_pos, hdisj_sum, hdisj_prob, fun heq ↦ ⟨fun hpL ↦ ?_, fun hpR ↦ ?_⟩⟩
  · have hΓL : C - xMinus 8 = Γ := by rw [hΓ_def, heq, max_self]
    linarith [hsumL_gt hΓL, hpL.sum_eq_one]
  · have hΓR : xPlus 8 - C = Γ := by rw [hΓ_def, ← heq, max_self]
    linarith [hsumR_gt hΓR, hpR.sum_eq_one]

/-- First-difference increment vector of normalized right thresholds:
$\Delta \tilde{X}_1^{(+)} = \tilde{X}_1^{(+)}$ and
$\Delta \tilde{X}_{j+1}^{(+)} = \tilde{X}_{j+1}^{(+)} - \tilde{X}_j^{(+)}$. -/
noncomputable def normRightIncrements (C : ℝ) (xPlus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) : ℝ :=
  if h0 : j.1 = 0 then normRightThresh C xPlus Γ 0
  else normRightThresh C xPlus Γ j - normRightThresh C xPlus Γ ⟨j.1 - 1, by omega⟩

/-- First-difference increment vector of normalized left thresholds:
$\Delta \tilde{X}_1^{(-)} = \tilde{X}_1^{(-)}$ and
$\Delta \tilde{X}_{j+1}^{(-)} = \tilde{X}_{j+1}^{(-)} - \tilde{X}_j^{(-)}$. -/
noncomputable def normLeftIncrements (C : ℝ) (xMinus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) : ℝ :=
  if h0 : j.1 = 0 then normLeftThresh C xMinus Γ 0
  else normLeftThresh C xMinus Γ j - normLeftThresh C xMinus Γ ⟨j.1 - 1, by omega⟩

private lemma telescoping_fin9_diff (f : Fin 9 → ℝ) :
    (∑ j : Fin 9, if _h0 : j.1 = 0 then f 0 else f j - f ⟨j.1 - 1, by omega⟩) = f 8 := by
  have hs1 : (Fin.succ 0 : Fin 9) = 1 := rfl
  have hs2 : ((Fin.succ 0 : Fin 8).succ : Fin 9) = 2 := rfl
  have hs3 : (((Fin.succ 0 : Fin 7).succ : Fin 8).succ : Fin 9) = 3 := rfl
  have hs4 : ((((Fin.succ 0 : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 4 := rfl
  have hs5 : (((((Fin.succ 0 : Fin 5).succ : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) =
      5 := rfl
  have hs6 : ((((((Fin.succ 0 : Fin 4).succ : Fin 5).succ : Fin 6).succ : Fin 7).succ :
      Fin 8).succ : Fin 9) = 6 := rfl
  have hs7 : (((((((Fin.succ 0 : Fin 3).succ : Fin 4).succ : Fin 5).succ : Fin 6).succ :
      Fin 7).succ : Fin 8).succ : Fin 9) = 7 := rfl
  have hs8 : ((((((((Fin.succ 0 : Fin 2).succ : Fin 3).succ : Fin 4).succ : Fin 5).succ :
      Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 8 := rfl
  have h1 : (1 : Fin 9).1 = 1 := rfl
  have h2 : (2 : Fin 9).1 = 2 := rfl
  have h3 : (3 : Fin 9).1 = 3 := rfl
  have h4 : (4 : Fin 9).1 = 4 := rfl
  have h5 : (5 : Fin 9).1 = 5 := rfl
  have h6 : (6 : Fin 9).1 = 6 := rfl
  have h7 : (7 : Fin 9).1 = 7 := rfl
  have h8 : (8 : Fin 9).1 = 8 := rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  simp only [Fin.val_zero, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceDIte, Nat.one_ne_zero,
    Nat.reduceEqDiff, Nat.add_one_sub_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  ring

/-- Repaired Section 4.1 normalization: the first differences `normLeftIncrements` and
`normRightIncrements` are strictly positive, sum to $\tilde{X}_9^{(\pm)} \le 1$, and form a
valid `IsProbDist` on whichever side attains $\Gamma = \max(C - X_9^{(-)}, X_9^{(+)} - C)$. -/
theorem erratum2_repaired_increments_isProbDist {C : ℝ} {xMinus xPlus : Fin 9 → ℝ}
    (hanti : StrictAnti (leftGridPoint (xMinus 8) (Fin.init xMinus) C))
    (hmono : StrictMono (rightGridPoint C (Fin.init xPlus) (xPlus 8))) :
    let Γ : ℝ := bandwidthScale C (xMinus 8) (xPlus 8)
    (∀ j : Fin 9, 0 < normLeftIncrements C xMinus Γ j ∧ 0 < normRightIncrements C xPlus Γ j) ∧
      ∑ j : Fin 9, normLeftIncrements C xMinus Γ j = normLeftThresh C xMinus Γ 8 ∧
      ∑ j : Fin 9, normRightIncrements C xPlus Γ j = normRightThresh C xPlus Γ 8 ∧
      (IsProbDist (normLeftIncrements C xMinus Γ) ∨
        IsProbDist (normRightIncrements C xPlus Γ)) := by
  intro Γ
  have hΓ_def : Γ = max (C - xMinus 8) (xPlus 8 - C) :=
    bandwidthScale_def C (xMinus 8) (xPlus 8)
  have hxM_lt : ∀ j : Fin 9, xMinus j < C := fun j ↦ by
    rw [← leftGridPoint_succ_eq (xMinus := xMinus) (C := C) j,
      ← leftGridPoint_zero (xMinus 8) (Fin.init xMinus) C]
    exact hanti (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))
  have hxP_gt : ∀ j : Fin 9, C < xPlus j := fun j ↦ by
    rw [← rightGridPoint_zero C (Fin.init xPlus) (xPlus 8),
      ← rightGridPoint_succ_eq (xPlus := xPlus) (C := C) j]
    exact hmono (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))
  have hΓ_pos : 0 < Γ :=
    hΓ_def ▸ (sub_pos.mpr (hxP_gt 8)).trans_le (le_max_right _ _)
  have hxM_anti : StrictAnti xMinus := fun a b hab ↦ by
    rw [← leftGridPoint_succ_eq (xMinus := xMinus) (C := C) a,
      ← leftGridPoint_succ_eq (xMinus := xMinus) (C := C) b]
    exact hanti (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hab))
  have hxP_mono : StrictMono xPlus := fun a b hab ↦ by
    rw [← rightGridPoint_succ_eq (xPlus := xPlus) (C := C) a,
      ← rightGridPoint_succ_eq (xPlus := xPlus) (C := C) b]
    exact hmono (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hab))
  have hinc_pos :
      ∀ j : Fin 9,
        0 < normLeftIncrements C xMinus Γ j ∧ 0 < normRightIncrements C xPlus Γ j := by
    intro j
    rcases j with ⟨_ | k, hk⟩
    · have h0L : xMinus 0 < C := hxM_lt 0
      have h0R : C < xPlus 0 := hxP_gt 0
      simp only [normLeftIncrements, normRightIncrements, ↓reduceDIte, normLeftThresh_apply,
        normRightThresh_apply]
      exact ⟨div_pos (sub_pos.mpr h0L) hΓ_pos, div_pos (sub_pos.mpr h0R) hΓ_pos⟩
    · have hlt_idx : (⟨k, by omega⟩ : Fin 9) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
      have hL_lt : xMinus ⟨k + 1, hk⟩ < xMinus ⟨k, by omega⟩ := hxM_anti hlt_idx
      have hR_lt : xPlus ⟨k, by omega⟩ < xPlus ⟨k + 1, hk⟩ := hxP_mono hlt_idx
      simp only [normLeftIncrements, normRightIncrements, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_one_sub_one, normLeftThresh_apply, normRightThresh_apply]
      rw [← sub_div, ← sub_div]
      exact ⟨div_pos (by linarith) hΓ_pos, div_pos (by linarith) hΓ_pos⟩
  have hsumL :
      ∑ j : Fin 9, normLeftIncrements C xMinus Γ j = normLeftThresh C xMinus Γ 8 :=
    telescoping_fin9_diff (normLeftThresh C xMinus Γ)
  have hsumR :
      ∑ j : Fin 9, normRightIncrements C xPlus Γ j = normRightThresh C xPlus Γ 8 :=
    telescoping_fin9_diff (normRightThresh C xPlus Γ)
  refine ⟨hinc_pos, hsumL, hsumR, ?_⟩
  rcases le_total (C - xMinus 8) (xPlus 8 - C) with hle | hle
  · right
    refine ⟨fun j ↦ (hinc_pos j).2.le, ?_⟩
    have hΓeq : Γ = xPlus 8 - C := by rw [hΓ_def, max_eq_right hle]
    rw [hsumR, normRightThresh_apply, hΓeq, div_self (hΓeq ▸ hΓ_pos.ne')]
  · left
    refine ⟨fun j ↦ (hinc_pos j).1.le, ?_⟩
    have hΓeq : Γ = C - xMinus 8 := by rw [hΓ_def, max_eq_left hle]
    rw [hsumL, normLeftThresh_apply, hΓeq, div_self (hΓeq ▸ hΓ_pos.ne')]

end ErratumTwo

/-! ### Erratum 3: Reflected Left Endpoints and Bounded-Window Normalizer (`\eqref{eq:prop-}`) -/

section ErratumThree

/-- Literal left-side normalizer $\sum_{x \in g^{(-)}(R_i)} f(x)$ over $\{x \le C\}$ from
`\eqref{eq:propgamma1}`. -/
noncomputable def literalGamma1Minus (d : DiscreteScoreDist) (C : ℝ) : ℝ :=
  ∑ x ∈ d.supportLe C, d.pmf x

/-- Literal right-side normalizer $\sum_{x \in g^{(+)}(R_i)} f(x)$ over $\{x > C\}$ from
`\eqref{eq:propgamma1}`. -/
noncomputable def literalGamma1Plus (d : DiscreteScoreDist) (C : ℝ) : ℝ :=
  ∑ x ∈ d.supportGt C, d.pmf x

@[simp, grind =]
theorem literalGamma1Minus_apply (d : DiscreteScoreDist) (C : ℝ) :
    literalGamma1Minus d C = ∑ x ∈ d.supportLe C, d.pmf x :=
  rfl

@[simp, grind =]
theorem literalGamma1Plus_apply (d : DiscreteScoreDist) (C : ℝ) :
    literalGamma1Plus d C = ∑ x ∈ d.supportGt C, d.pmf x :=
  rfl

/-- Literal formula from `\eqref{eq:prop-}` using right-side endpoint $Y_{j-1}^{(+)}$ instead of
$Y_{j-1}^{(-)}$ for $j = 2, \dots, 9$. -/
noncomputable def literalReflectedLeftProbs (d : DiscreteScoreDist) (C : ℝ)
    (yMinus yPlus : Fin 9 → ℝ) (j : Fin 9) : ℝ :=
  (if h0 : j.1 = 0 then d.intervalProb (yMinus 0) C
   else d.intervalProb (yMinus j) (yPlus ⟨j.1 - 1, by omega⟩)) /
    d.intervalProb (yMinus 8) C

/-- Counterexample to `\eqref{eq:prop-}` line 386: on `symmetricBenfordEighteenDist` at $C = 0$,
replacing $Y_{j-1}^{(-)}$ by $Y_{j-1}^{(+)}$ produces overlapping intervals straddling $C = 0$
whose sum equals $\sum_{d=0}^8 (17 - 2d) B_d > 31 B_0 > 9.33 > 9$, violating `IsProbDist`. -/
theorem erratum3a_wrong_endpoint_sum_gt_nine :
    let yPlus : Fin 9 → ℝ := symmRightThresholds
    let yMinus : Fin 9 → ℝ := reflectLeftThresh 0 yPlus
    9 < ∑ j : Fin 9, literalReflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus yPlus j ∧
      ¬ IsProbDist (literalReflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus yPlus) := by
  intro yPlus yMinus
  have hyPlus_val : ∀ k : Fin 9, yPlus k = (k.1 : ℝ) + 3 / 2 :=
    symmRightThresholds_apply
  have hyMinus_val : ∀ k : Fin 9, yMinus k = -((k.1 : ℝ) + 3 / 2) := fun k ↦ by
    dsimp only [yMinus]
    rw [reflectLeftThresh_apply, hyPlus_val]
    ring
  have hwin : symmetricBenfordEighteenDist.intervalProb (yMinus 8) 0 = 1 / 2 := by
    rw [symmetricBenfordEighteenDist_intervalProb, Fintype.sum_sum_type]
    have hL :
        (∑ i : Fin 9,
          if yMinus 8 ≤ symmEighteenPts (Sum.inl i) ∧ symmEighteenPts (Sum.inl i) < 0 then
            halfBenfordEighteenWeights (Sum.inl i) else 0) = 1 / 2 := by
      have hterm : ∀ i : Fin 9,
          (if yMinus 8 ≤ symmEighteenPts (Sum.inl i) ∧ symmEighteenPts (Sum.inl i) < 0 then
            halfBenfordEighteenWeights (Sum.inl i) else 0) = benfordFirstDigit i / 2 := fun i ↦ by
        have hlo : yMinus 8 = -(19 / 2) := by
          rw [hyMinus_val]
          have h8 : (8 : Fin 9).1 = 8 := rfl
          rw [h8]
          norm_num
        have hi1 : yMinus 8 ≤ symmEighteenPts (Sum.inl i) := by
          rw [hlo, symmEighteenPts_inl]
          have : (i.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le i)
          linarith
        have hi2 : symmEighteenPts (Sum.inl i) < 0 := by
          rw [symmEighteenPts_inl]
          have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          linarith
        exact (ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hi1, hi2⟩ nh).trans
          (halfBenfordEighteenWeights_inl i)
      simp_rw [hterm, ← Finset.sum_div, sum_benfordFirstDigit]
    have hR :
        (∑ i : Fin 9,
          if yMinus 8 ≤ symmEighteenPts (Sum.inr i) ∧ symmEighteenPts (Sum.inr i) < 0 then
            halfBenfordEighteenWeights (Sum.inr i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpos : 0 < symmEighteenPts (Sum.inr i) := by
        rw [symmEighteenPts_inr]
        positivity
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hpos.le)
    rw [hL, hR, add_zero]
  have hterm_exact : ∀ j : Fin 9,
      literalReflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus yPlus j =
        (∑ i : Fin 9, if i.1 ≤ j.1 then benfordFirstDigit i else 0) +
          (∑ i : Fin 9, if i.1 < j.1 then benfordFirstDigit i else 0) := by
    intro j
    rw [literalReflectedLeftProbs, hwin]
    set hi : ℝ := if h0 : j.1 = 0 then 0 else yPlus ⟨j.1 - 1, by omega⟩
    have hhi_val : hi = if j.1 = 0 then 0 else (j.1 : ℝ) + 1 / 2 := by
      dsimp only [hi]
      split_ifs with h0
      · rfl
      · rw [hyPlus_val]
        have hj1 : ((⟨j.1 - 1, by omega⟩ : Fin 9).1 : ℝ) = (j.1 : ℝ) - 1 := by
          simp only
          have : 1 ≤ j.1 := Nat.pos_of_ne_zero h0
          rw [Nat.cast_sub this]
          norm_num
        rw [hj1]
        ring
    have hnum_eq :
        (if h0 : j.1 = 0 then symmetricBenfordEighteenDist.intervalProb (yMinus 0) 0
         else symmetricBenfordEighteenDist.intervalProb (yMinus j) (yPlus ⟨j.1 - 1, by omega⟩)) =
          symmetricBenfordEighteenDist.intervalProb (yMinus j) hi := by
      dsimp only [hi]
      split_ifs with h0
      · have hj0 : j = 0 := Fin.ext h0
        subst hj0
        rfl
      · rfl
    rw [hnum_eq, symmetricBenfordEighteenDist_intervalProb, Fintype.sum_sum_type]
    have hL_sum :
        (∑ i : Fin 9,
          if yMinus j ≤ symmEighteenPts (Sum.inl i) ∧ symmEighteenPts (Sum.inl i) < hi then
            halfBenfordEighteenWeights (Sum.inl i) else 0) =
          (∑ i : Fin 9, if i.1 ≤ j.1 then benfordFirstDigit i else 0) / 2 := by
      have htermL : ∀ i : Fin 9,
          (if yMinus j ≤ symmEighteenPts (Sum.inl i) ∧ symmEighteenPts (Sum.inl i) < hi then
            halfBenfordEighteenWeights (Sum.inl i) else 0) =
            (if i.1 ≤ j.1 then benfordFirstDigit i else 0) / 2 := fun i ↦ by
        have hP : (yMinus j ≤ symmEighteenPts (Sum.inl i) ∧ symmEighteenPts (Sum.inl i) < hi) ↔
            i.1 ≤ j.1 := by
          rw [hyMinus_val, symmEighteenPts_inl, hhi_val]
          constructor
          · rintro ⟨h1, _⟩
            by_contra hlt
            have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
            linarith
          · intro hij
            have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
            have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
            have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
            refine ⟨by linarith, ?_⟩
            split_ifs <;> linarith
        by_cases hij : i.1 ≤ j.1
        · exact (ite_eq_left_iff.mpr fun nh ↦ absurd (hP.mpr hij) nh).trans
            (by simp [hij, halfBenfordEighteenWeights_inl])
        · exact (ite_eq_right_iff.mpr fun h ↦ absurd (hP.mp h) hij).trans
            (by simp [hij])
      simp_rw [htermL, ← Finset.sum_div]
    have hR_sum :
        (∑ i : Fin 9,
          if yMinus j ≤ symmEighteenPts (Sum.inr i) ∧ symmEighteenPts (Sum.inr i) < hi then
            halfBenfordEighteenWeights (Sum.inr i) else 0) =
          (∑ i : Fin 9, if i.1 < j.1 then benfordFirstDigit i else 0) / 2 := by
      have htermR : ∀ i : Fin 9,
          (if yMinus j ≤ symmEighteenPts (Sum.inr i) ∧ symmEighteenPts (Sum.inr i) < hi then
            halfBenfordEighteenWeights (Sum.inr i) else 0) =
            (if i.1 < j.1 then benfordFirstDigit i else 0) / 2 := fun i ↦ by
        have hP : (yMinus j ≤ symmEighteenPts (Sum.inr i) ∧ symmEighteenPts (Sum.inr i) < hi) ↔
            i.1 < j.1 := by
          rw [hyMinus_val, symmEighteenPts_inr, hhi_val]
          have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
          split_ifs with hj_zero
          · simp only [hj_zero, not_lt_zero, iff_false, not_and]
            intro _
            linarith
          · constructor
            · rintro ⟨_, h2⟩
              by_contra hle
              have hge : (j.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr (by omega)
              linarith
            · intro hij
              have hij' : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
              exact ⟨by linarith, by linarith⟩
        by_cases hij : i.1 < j.1
        · exact (ite_eq_left_iff.mpr fun nh ↦ absurd (hP.mpr hij) nh).trans
            (by simp [hij, halfBenfordEighteenWeights_inr])
        · exact (ite_eq_right_iff.mpr fun h ↦ absurd (hP.mp h) hij).trans
            (by simp [hij])
      simp_rw [htermR, ← Finset.sum_div]
    rw [hL_sum, hR_sum]
    ring
  have sum9 : ∀ f : Fin 9 → ℝ,
      ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    have hs1 : (Fin.succ 0 : Fin 9) = 1 := rfl
    have hs2 : ((Fin.succ 0 : Fin 8).succ : Fin 9) = 2 := rfl
    have hs3 : (((Fin.succ 0 : Fin 7).succ : Fin 8).succ : Fin 9) = 3 := rfl
    have hs4 : ((((Fin.succ 0 : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 4 := rfl
    have hs5 : (((((Fin.succ 0 : Fin 5).succ : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) =
        5 := rfl
    have hs6 : ((((((Fin.succ 0 : Fin 4).succ : Fin 5).succ : Fin 6).succ : Fin 7).succ :
        Fin 8).succ : Fin 9) = 6 := rfl
    have hs7 : (((((((Fin.succ 0 : Fin 3).succ : Fin 4).succ : Fin 5).succ : Fin 6).succ :
        Fin 7).succ : Fin 8).succ : Fin 9) = 7 := rfl
    have hs8 : ((((((((Fin.succ 0 : Fin 2).succ : Fin 3).succ : Fin 4).succ : Fin 5).succ :
        Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 8 := rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    ring
  have hsum_exact :
      ∑ j : Fin 9, literalReflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus yPlus j =
        17 * benfordFirstDigit 0 + 15 * benfordFirstDigit 1 + 13 * benfordFirstDigit 2 +
          11 * benfordFirstDigit 3 + 9 * benfordFirstDigit 4 + 7 * benfordFirstDigit 5 +
          5 * benfordFirstDigit 6 + 3 * benfordFirstDigit 7 + benfordFirstDigit 8 := by
    simp_rw [hterm_exact, sum9]
    have h0 : (0 : Fin 9).1 = 0 := rfl
    have h1 : (1 : Fin 9).1 = 1 := rfl
    have h2 : (2 : Fin 9).1 = 2 := rfl
    have h3 : (3 : Fin 9).1 = 3 := rfl
    have h4 : (4 : Fin 9).1 = 4 := rfl
    have h5 : (5 : Fin 9).1 = 5 := rfl
    have h6 : (6 : Fin 9).1 = 6 := rfl
    have h7 : (7 : Fin 9).1 = 7 := rfl
    have h8 : (8 : Fin 9).1 = 8 := rfl
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, le_rfl, zero_le, Nat.reduceLeDiff,
      Nat.lt_irrefl, Nat.zero_lt_succ, Nat.reduceLT, Nat.not_succ_lt_self, ↓reduceIte, add_zero]
    ring
  have h012 : benfordFirstDigit 0 + benfordFirstDigit 1 + benfordFirstDigit 2 =
      2 * benfordFirstDigit 0 := by
    simp only [benfordFirstDigit_eq_logb]
    have h2 : (1 + (((0 : Fin 9).1 : ℝ) + 1)⁻¹) = 2 := by norm_num
    have h32 : (1 + (((1 : Fin 9).1 : ℝ) + 1)⁻¹) = 3 / 2 := by norm_num
    have h43 : (1 + (((2 : Fin 9).1 : ℝ) + 1)⁻¹) = 4 / 3 := by norm_num
    rw [h2, h32, h43, ← Real.logb_mul (by norm_num) (by norm_num),
      ← Real.logb_mul (by norm_num) (by norm_num)]
    have h4 : (2 : ℝ) * (3 / 2) * (4 / 3) = 2 * 2 := by norm_num
    rw [h4, Real.logb_mul (by norm_num) (by norm_num)]
    ring
  have h12 : benfordFirstDigit 2 < benfordFirstDigit 1 :=
    benfordFirstDigit_strictAnti (by decide : (1 : Fin 9) < 2)
  have hb0 := benfordFirstDigit_zero_gt
  have hb3 := (benfordFirstDigit_pos 3).le
  have hb4 := (benfordFirstDigit_pos 4).le
  have hb5 := (benfordFirstDigit_pos 5).le
  have hb6 := (benfordFirstDigit_pos 6).le
  have hb7 := (benfordFirstDigit_pos 7).le
  have hb8 := (benfordFirstDigit_pos 8).le
  have hsum_gt :
      9 < ∑ j : Fin 9, literalReflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus yPlus j := by
    rw [hsum_exact]
    linarith
  exact ⟨hsum_gt, fun hp ↦ by linarith [hp.sum_eq_one]⟩

/-- Literal reflected right-side bin probabilities normalized by full right half-line mass
$\gamma_1^{(+)} = \sum_{x \in g^{(+)}(R_i)} f(x)$ from `\eqref{eq:propgamma1}` instead of
bounded window mass $[C, Y_9^{(+)})$. -/
noncomputable def literalFullTailReflectedRightProbs (d : DiscreteScoreDist) (C : ℝ)
    (yPlus : Fin 9 → ℝ) (j : Fin 9) : ℝ :=
  d.intervalProb
      (rightGridPoint C (Fin.init yPlus) (yPlus 8) j.castSucc)
      (rightGridPoint C (Fin.init yPlus) (yPlus 8) j.succ) /
    literalGamma1Plus d C

@[simp, grind =]
theorem literalFullTailReflectedRightProbs_apply (d : DiscreteScoreDist) (C : ℝ)
    (yPlus : Fin 9 → ℝ) (j : Fin 9) :
    literalFullTailReflectedRightProbs d C yPlus j =
      d.intervalProb
          (rightGridPoint C (Fin.init yPlus) (yPlus 8) j.castSucc)
          (rightGridPoint C (Fin.init yPlus) (yPlus 8) j.succ) /
        literalGamma1Plus d C :=
  rfl

/-- Counterexample to full-tail normalization `\eqref{eq:propgamma1}` in Section 4.2: whenever any
positive probability mass lies at or above $Y_9^{(+)}$ (`d.intervalProb C (yPlus 8) <
literalGamma1Plus d C`, which equals `d.rightHalfMass C` whenever `d.pmf C = 0`), the $9$ bin
probabilities sum strictly below $1$ and fail `IsProbDist`. -/
theorem erratum3b_full_tail_normalizer_lt_one (d : DiscreteScoreDist) {C : ℝ}
    {yPlus : Fin 9 → ℝ}
    (hmono : StrictMono (rightGridPoint C (Fin.init yPlus) (yPlus 8)))
    (hlt : d.intervalProb C (yPlus 8) < literalGamma1Plus d C) :
    (d.pmf C = 0 → literalGamma1Plus d C = d.rightHalfMass C) ∧
      ∑ j : Fin 9, literalFullTailReflectedRightProbs d C yPlus j =
        d.intervalProb C (yPlus 8) / literalGamma1Plus d C ∧
      ∑ j : Fin 9, literalFullTailReflectedRightProbs d C yPlus j < 1 ∧
      ¬ IsProbDist (literalFullTailReflectedRightProbs d C yPlus) := by
  have hpos : 0 < literalGamma1Plus d C :=
    (d.intervalProb_nonneg C (yPlus 8)).trans_lt hlt
  have heq_half : d.pmf C = 0 → literalGamma1Plus d C = d.rightHalfMass C := fun hC ↦ by
    have hR := d.rightHalfMass_eq_sum_supportGt_add C
    rw [hC, add_zero] at hR
    exact hR.symm
  have hsum :
      ∑ j : Fin 9, literalFullTailReflectedRightProbs d C yPlus j =
        d.intervalProb C (yPlus 8) / literalGamma1Plus d C := by
    simp_rw [literalFullTailReflectedRightProbs_apply, ← Finset.sum_div,
      sum_intervalProb_rightGridPoint d hmono]
  have hsum_lt : ∑ j : Fin 9, literalFullTailReflectedRightProbs d C yPlus j < 1 := by
    rw [hsum, div_lt_one hpos]
    exact hlt
  exact ⟨heq_half, hsum, hsum_lt, fun hp ↦ by linarith [hp.sum_eq_one]⟩

/-- Concrete witness for `erratum3b_full_tail_normalizer_lt_one` on `hierarchicalBenfordDist` at
cutoff $C = 0$ and Step-2 grid $Y^{(+)} = (1/10, \dots, 8/10, 1)$: here $\gamma_1^{(+)} = 1/2$,
the active window mass on $[0, 1)$ is $B_0 / 2$, and the literal `\eqref{eq:propgamma1}`
normalized probabilities sum to $B_0 < 1$, failing `IsProbDist`, whereas `reflectedRightProbs` is
a valid `IsProbDist`. -/
theorem erratum3b_concrete_full_tail_witness :
    let yPlus : Fin 9 → ℝ := fun k ↦ if k.1 = 8 then 1 else ((k.1 : ℝ) + 1) / 10
    literalGamma1Plus hierarchicalBenfordDist 0 = 1 / 2 ∧
      ∑ j : Fin 9, literalFullTailReflectedRightProbs hierarchicalBenfordDist 0 yPlus j =
        benfordFirstDigit 0 ∧
      ∑ j : Fin 9, literalFullTailReflectedRightProbs hierarchicalBenfordDist 0 yPlus j < 1 ∧
      ¬ IsProbDist (literalFullTailReflectedRightProbs hierarchicalBenfordDist 0 yPlus) ∧
      IsProbDist (reflectedRightProbs hierarchicalBenfordDist 0 yPlus) := by
  intro yPlus
  have hγ : literalGamma1Plus hierarchicalBenfordDist 0 = 1 / 2 := by
    rw [literalGamma1Plus_apply, hierarchicalBenfordDist.supportGt_apply, Finset.sum_filter,
      ← hierarchicalBenfordDist_intervalProb_zero_ten,
      hierarchicalBenfordDist.intervalProb_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.le, hierarchicalBenfordDist_pos_support_lt_ten x hx h1⟩ h2
    · rcases eq_or_lt_of_le h2.1 with rfl | hpos
      · exact hierarchicalBenfordDist_pmf_zero.symm
      · exact absurd hpos h1
    · rfl
  have hy8 : yPlus 8 = 1 := by simp [yPlus]
  have hmono : StrictMono (rightGridPoint 0 (Fin.init yPlus) (yPlus 8)) := by
    rw [strictMono_rightGridPoint_iff, hy8]
    refine ⟨?_, fun a b hab ↦ ?_, ?_⟩
    · simp only [Fin.init_def, yPlus]
      norm_num
    · have ha8 : a.1 ≠ 8 := by omega
      have hb8 : b.1 ≠ 8 := by omega
      simp only [Fin.init_def, Fin.val_castSucc, yPlus, ha8, hb8, ↓reduceIte]
      have hab' : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
      linarith
    · simp only [Fin.init_def, yPlus]
      norm_num
  have hwin : hierarchicalBenfordDist.intervalProb 0 (yPlus 8) = benfordFirstDigit 0 / 2 := by
    rw [hy8, hierarchicalBenfordDist_intervalProb_zero_one]
  have hb0_lt : benfordFirstDigit 0 < 1 := by
    have hsum := sum_benfordFirstDigit
    have hrem : (0 : ℝ) < ∑ j : Fin 8, benfordFirstDigit j.succ :=
      Finset.sum_pos (fun j _ ↦ benfordFirstDigit_pos j.succ) Finset.univ_nonempty
    rw [Fin.sum_univ_succ] at hsum
    linarith
  have hlt : hierarchicalBenfordDist.intervalProb 0 (yPlus 8) <
      literalGamma1Plus hierarchicalBenfordDist 0 := by
    rw [hwin, hγ]
    linarith
  obtain ⟨_, hsum_eq, hsum_lt, hnot_prob⟩ :=
    erratum3b_full_tail_normalizer_lt_one hierarchicalBenfordDist hmono hlt
  have hsum_b0 :
      ∑ j : Fin 9, literalFullTailReflectedRightProbs hierarchicalBenfordDist 0 yPlus j =
        benfordFirstDigit 0 := by
    rw [hsum_eq, hwin, hγ]
    ring
  have hposR : 0 < hierarchicalBenfordDist.intervalProb 0 (yPlus 8) := by
    rw [hwin]
    exact div_pos (benfordFirstDigit_pos 0) (by norm_num)
  exact ⟨hγ, hsum_b0, hsum_lt, hnot_prob,
    isProbDist_reflectedRightProbs hierarchicalBenfordDist hmono hposR⟩

/-- Repaired Section 4.2 reflected probabilities: using contiguous left intervals $[Y_j^{(-)},
Y_{j-1}^{(-)})$ and active window normalizers (`reflectedRightProbs`, `reflectedLeftProbs`)
always yields valid `IsProbDist` distributions on $\mathrm{Fin}\,9$. -/
theorem erratum3_repaired_isProbDist (d : DiscreteScoreDist) {C : ℝ}
    {yPlus yMinus : Fin 9 → ℝ}
    (hmono : StrictMono (rightGridPoint C (Fin.init yPlus) (yPlus 8)))
    (hposR : 0 < d.intervalProb C (yPlus 8))
    (hanti : StrictAnti (leftGridPoint (yMinus 8) (Fin.init yMinus) C))
    (hposL : 0 < d.intervalProb (yMinus 8) C) :
    IsProbDist (reflectedRightProbs d C yPlus) ∧ IsProbDist (reflectedLeftProbs d C yMinus) :=
  ⟨isProbDist_reflectedRightProbs d hmono hposR, isProbDist_reflectedLeftProbs d hanti hposL⟩

end ErratumThree

/-! ### Erratum 4: Off-by-One Bandwidth Index (`\eqref{nstar}`) & Cutoff Atom Mismatch -/

section ErratumFour

/-- Literal off-by-one rule from `\eqref{nstar}` testing $\mathrm{MAD}_{n-1}^{(\pm)} < \alpha$
over $n \in \{1, \dots, N\}$. -/
noncomputable def literalOptimalBandwidthIndex (N : ℕ) (madMinus madPlus : ℕ → ℝ)
    (α : ℝ) : Option ℕ :=
  let s : Finset ℕ :=
    (Finset.Icc 1 N).filter fun n ↦ madMinus (n - 1) < α ∧ madPlus (n - 1) < α
  if hs : s.Nonempty then some (s.max' hs) else none

/-- Counterexample to `\eqref{nstar}`: when index $0$ is zero-initialized (`madMinus 0 = 0`,
`madPlus 0 = 0`), literal `\eqref{nstar}` selects `some 5` on Table `\ref{tab:BW1}` (Meyersson
2014, where $\mathrm{MAD}_5^{(+)} = 0.0114 \ge 0.006$) instead of the true $n_\alpha^\star = 4$,
and selects `some 7` on Table `\ref{tab:BW3}` (Londoño Vélez et al. 2020, where
$\mathrm{MAD}_7^{(+)} = 0.0068 \ge 0.006$) instead of the true $n_\alpha^\star = 6$. -/
theorem erratum4a_nstar_off_by_one_shift :
    let mMinus : ℕ → ℝ := fun n ↦ if n = 0 then 0 else meyerssonMadMinus n
    let mPlus : ℕ → ℝ := fun n ↦ if n = 0 then 0 else meyerssonMadPlus n
    let lMinus : ℕ → ℝ := fun n ↦ if n = 0 then 0 else londonoMadMinus n
    let lPlus : ℕ → ℝ := fun n ↦ if n = 0 then 0 else londonoMadPlus n
    literalOptimalBandwidthIndex 10 mMinus mPlus (6 / 1000) = some 5 ∧
      optimalBandwidthIndex 10 meyerssonMadMinus meyerssonMadPlus (6 / 1000) = some 4 ∧
      ¬ (meyerssonMadPlus 5 < 6 / 1000) ∧
      literalOptimalBandwidthIndex 10 lMinus lPlus (6 / 1000) = some 7 ∧
      optimalBandwidthIndex 10 londonoMadMinus londonoMadPlus (6 / 1000) = some 6 ∧
      ¬ (londonoMadPlus 7 < 6 / 1000) := by
  intro mMinus mPlus lMinus lPlus
  have hm_lit : literalOptimalBandwidthIndex 10 mMinus mPlus (6 / 1000) = some 5 := by
    rw [literalOptimalBandwidthIndex]
    have h5 : 5 ∈ (Finset.Icc 1 10).filter
        (fun n ↦ mMinus (n - 1) < 6 / 1000 ∧ mPlus (n - 1) < 6 / 1000) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      norm_num [mMinus, mPlus, meyerssonMadMinus_4, meyerssonMadPlus_4]
    split_ifs with hs
    · congr 1
      refine le_antisymm (Finset.max'_le _ hs 5 fun m hm ↦ ?_) (Finset.le_max' _ 5 h5)
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      by_contra! hgt
      have hm_cases : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [mPlus, meyerssonMadPlus_5, meyerssonMadPlus_6, meyerssonMadPlus_7,
          meyerssonMadPlus_8, meyerssonMadPlus_9] at hm
    · exact absurd ⟨5, h5⟩ hs
  have hl_lit : literalOptimalBandwidthIndex 10 lMinus lPlus (6 / 1000) = some 7 := by
    rw [literalOptimalBandwidthIndex]
    have h7 : 7 ∈ (Finset.Icc 1 10).filter
        (fun n ↦ lMinus (n - 1) < 6 / 1000 ∧ lPlus (n - 1) < 6 / 1000) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      norm_num [lMinus, lPlus, londonoMadMinus_6, londonoMadPlus_6]
    split_ifs with hs
    · congr 1
      refine le_antisymm (Finset.max'_le _ hs 7 fun m hm ↦ ?_) (Finset.le_max' _ 7 h7)
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      by_contra! hgt
      have hm_cases : m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm_cases with rfl | rfl | rfl <;>
        norm_num [lPlus, londonoMadPlus_7, londonoMadPlus_8, londonoMadPlus_9] at hm
    · exact absurd ⟨7, h7⟩ hs
  refine ⟨hm_lit, meyersson_optimal_bandwidth_eq_four, ?_,
    hl_lit, londono_optimal_bandwidth_eq_six, ?_⟩
  · norm_num [meyerssonMadPlus_5]
  · norm_num [londonoMadPlus_7]

/-- Exact cutoff-atom discrepancy between `\eqref{eq:propgamma1}` (`{x ≤ C}` / `{x > C}`) and the
half-open intervals $(-\infty, C)$ and $[C, +\infty)$ in `\eqref{eq:prop1}`: whenever an atom
$f(C) > 0$ sits at the cutoff, `leftHalfMass` falls short of `literalGamma1Minus` by $f(C)$ while
`rightHalfMass` exceeds `literalGamma1Plus` by $f(C)$. -/
theorem erratum4b_cutoff_atom_mass_mismatch (d : DiscreteScoreDist) (C : ℝ) :
    d.leftHalfMass C = literalGamma1Minus d C - d.pmf C ∧
      d.rightHalfMass C = literalGamma1Plus d C + d.pmf C ∧
      (0 < d.pmf C →
        d.leftHalfMass C < literalGamma1Minus d C ∧
          literalGamma1Plus d C < d.rightHalfMass C) := by
  have hL : d.leftHalfMass C = literalGamma1Minus d C - d.pmf C :=
    d.leftHalfMass_eq_sum_supportLe_sub C
  have hR : d.rightHalfMass C = literalGamma1Plus d C + d.pmf C :=
    d.rightHalfMass_eq_sum_supportGt_add C
  refine ⟨hL, hR, fun hpos ↦ ⟨by linarith, by linarith⟩⟩

/-- Concrete $3$-point distribution on $\{-1, 0, 1\}$ with atom $f(0) = 1/3 > 0$ at $C = 0$,
exhibiting the strict inequality `leftHalfMass d 0 = 1/3 < 2/3 = literalGamma1Minus d 0` and
`literalGamma1Plus d 0 = 1/3 < 2/3 = rightHalfMass d 0`. -/
theorem erratum4b_concrete_cutoff_atom_witness :
    let d : DiscreteScoreDist := DiscreteScoreDist.ofSample (![-1, 0, 1] : Fin 3 → ℝ)
    d.pmf 0 = 1 / 3 ∧
      d.leftHalfMass 0 = 1 / 3 ∧ literalGamma1Minus d 0 = 2 / 3 ∧
      literalGamma1Plus d 0 = 1 / 3 ∧ d.rightHalfMass 0 = 2 / 3 := by
  intro d
  have h0 : d.pmf 0 = 1 / 3 := by
    rw [DiscreteScoreDist.ofSample_pmf]
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ (![-1, 0, 1] : Fin 3 → ℝ) k = 0) = {1} := by
      ext k
      fin_cases k <;> simp
    rw [hfilt, Finset.card_singleton]
    norm_num
  have hsupp : d.support = {-1, 0, 1} := by
    rw [DiscreteScoreDist.ofSample_support]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have hL : d.leftHalfMass 0 = 1 / 3 := by
    rw [d.leftHalfMass_def, hsupp, Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    have hm1 : d.pmf (-1) = 1 / 3 := by
      rw [DiscreteScoreDist.ofSample_pmf]
      have hk :
          (Finset.univ.filter fun k : Fin 3 ↦ (![-1, 0, 1] : Fin 3 → ℝ) k = -1) = {0} := by
        ext k
        fin_cases k
        · simp
        · simp
        · simp
          norm_num
      rw [hk, Finset.card_singleton]
      norm_num
    norm_num [hm1]
  have hR : d.rightHalfMass 0 = 2 / 3 := by
    linarith [d.leftHalfMass_add_rightHalfMass 0]
  obtain ⟨hL_eq, hR_eq, _⟩ := erratum4b_cutoff_atom_mass_mismatch d 0
  refine ⟨h0, hL, by linarith, by linarith, hR⟩

end ErratumFour

end Papers.arxiv_2607_13564
