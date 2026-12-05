module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Remasking
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Information-Theoretic Quantities and Two-Time Mutual Information Derivatives

This module formalizes the information-theoretic foundations and partial derivative identities of
`arXiv:2608.23554v1` (Section 1.3, Appendix B `appendix/technical.tex` lines 1–35, and Appendix D.1
`appendix/proofs_tech.tex` lines 1–75):

1. **Entropy, conditional entropy, mutual information, total correlation, and dual total
   correlation** (`introduction.tex` Eq. (1), `appendix/technical.tex` lines 3–6):
   `shannonEntropy`, `coordMarginal`, `coordEntropy`, `looEntropy`, `condCoordEntropy`,
   `coordMutualInfo`, `totalCorrelation`, `dualTotalCorrelation`, together with nonnegativity and
   upper bounds $\mathrm{DTC}(X) \le \mathrm{H}(X) \le d \log |\mathcal{V}|$ and
   $\mathrm{TC}(X) \ge 0$.
2. **Two-time mutual information $\mathrm{I}(X_t^i \,;\, X_v^{-i})$ and its first and second
   partial derivatives** (`\label{prop:it-results}`, `appendix/technical.tex` lines 8–35, proved
   in `appendix/proofs_tech.tex` lines 2–74):
   `twoTimeCoordMarginal`, `twoTimeCondEntropy`, `twoTimeMutualInfo`, `looProductRateMatrix`,
   `miPartialDerivV`, `coordEntropyDeriv`, `miPartialDerivT`, `miMixedPartialDeriv`, and all five
   parts (i)–(v) of Proposition 5.

## Main declarations

- `Papers.arxiv_2608_23554.shannonEntropy`, `Papers.arxiv_2608_23554.coordMarginal`,
  `Papers.arxiv_2608_23554.coordEntropy`, `Papers.arxiv_2608_23554.looEntropy`,
  `Papers.arxiv_2608_23554.condCoordEntropy`, `Papers.arxiv_2608_23554.coordMutualInfo`,
  `Papers.arxiv_2608_23554.totalCorrelation`, `Papers.arxiv_2608_23554.dualTotalCorrelation`.
- `Papers.arxiv_2608_23554.shannonEntropy_le_log_card`,
  `Papers.arxiv_2608_23554.shannonEntropy_le_card_mul_log`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_le_shannonEntropy`,
  `Papers.arxiv_2608_23554.totalCorrelation_nonneg`.
- `Papers.arxiv_2608_23554.twoTimeMutualInfo`, `Papers.arxiv_2608_23554.miPartialDerivV`,
  `Papers.arxiv_2608_23554.miPartialDerivT`, `Papers.arxiv_2608_23554.miMixedPartialDeriv`,
  `Papers.arxiv_2608_23554.prop_it_results_i`, `Papers.arxiv_2608_23554.prop_it_results_ii`,
  `Papers.arxiv_2608_23554.prop_it_results_iii`,
  `Papers.arxiv_2608_23554.hasDerivAt_dualTotalCorrelation`,
  `Papers.arxiv_2608_23554.hasDerivAt_totalCorrelation`,
  `Papers.arxiv_2608_23554.hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv`,
  `Papers.arxiv_2608_23554.miMixedPartialDeriv_nonneg`.

## Source correspondence

- `introduction.tex` (lines 38–42):
  `dualTotalCorrelation`, `dualTotalCorrelation_le_shannonEntropy`,
  `shannonEntropy_le_card_mul_log`.
- `appendix/technical.tex` (lines 1–36) &
  `appendix/proofs_tech.tex` (lines 1–76):
  `\label{prop:it-results}` (`prop_it_results_i`, `prop_it_results_ii`, `prop_it_results_iii`,
  `hasDerivAt_dualTotalCorrelation`, `hasDerivAt_totalCorrelation`,
  `hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv`, `miMixedPartialDeriv_nonneg`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Entropy, Conditional Entropy, Mutual Information, TC, and DTC -/

section InformationQuantities

variable {α : Type*} {d : ℕ} {V : Type*}

/-- Shannon entropy $\mathrm{H}(p) = -\sum_{x} p(x) \log p(x)$ of a discrete distribution
$p : \alpha \to \mathbb{R}$ (with the standard $0 \log 0 = 0$ convention from `Real.log 0 = 0`). -/
def shannonEntropy [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.log (p x)

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def [Fintype α] (p : α → ℝ) :
    shannonEntropy p = -∑ x : α, p x * Real.log (p x) := rfl

/-- Single-coordinate marginal probability
$\Pr(X^i = a) = \sum_{x^{-i} \in \mathcal{V}^{d-1}} \Pr(X = \mathrm{insertCoord}(i, x^{-i}, a))$. -/
def coordMarginal [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) (a : V) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → V, p (insertCoord i xMinus a)

/-- Definitional unfolding of `coordMarginal`. -/
lemma coordMarginal_def [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) (a : V) :
    coordMarginal p i a = ∑ xMinus : {j : Fin d // j ≠ i} → V, p (insertCoord i xMinus a) := rfl

theorem coordMarginal_nonneg [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin d) (a : V) :
    0 ≤ coordMarginal p i a :=
  sum_nonneg fun xMinus _ ↦ hp (insertCoord i xMinus a)

theorem le_coordMarginal [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : Fin d → V) (i : Fin d) :
    p x ≤ coordMarginal p i (x i) := by
  have hsingle : p (insertCoord i (eraseCoord x i) (x i)) ≤
      ∑ xMinus : {j : Fin d // j ≠ i} → V, p (insertCoord i xMinus (x i)) :=
    single_le_sum (fun xMinus _ ↦ hp (insertCoord i xMinus (x i))) (mem_univ (eraseCoord x i))
  rwa [insertCoord_eraseCoord_self] at hsingle

theorem le_looMarginal [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : Fin d → V) (i : Fin d) :
    p x ≤ looMarginal p i (eraseCoord x i) := by
  have hsingle : p (insertCoord i (eraseCoord x i) (x i)) ≤
      ∑ a : V, p (insertCoord i (eraseCoord x i) a) :=
    single_le_sum (fun a _ ↦ hp (insertCoord i (eraseCoord x i) a)) (mem_univ (x i))
  rwa [insertCoord_eraseCoord_self] at hsingle

/-- The single-coordinate marginal probabilities sum to the total mass $\sum_x p(x)$. -/
theorem sum_coordMarginal [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    ∑ a : V, coordMarginal p i a = ∑ x : Fin d → V, p x := by
  simp only [coordMarginal]
  rw [sum_comm, ← sum_equivCoordSplit i p]

/-- The leave-one-out marginal probabilities sum to the total mass $\sum_x p(x)$. -/
theorem sum_looMarginal [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    ∑ xMinus : {j : Fin d // j ≠ i} → V, looMarginal p i xMinus = ∑ x : Fin d → V, p x := by
  simp only [looMarginal_def, ← sum_equivCoordSplit i p]

theorem looMarginal_nonneg [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) :
    0 ≤ looMarginal p i xMinus :=
  sum_nonneg fun a _ ↦ hp (insertCoord i xMinus a)

/-- Single-coordinate Shannon entropy $\mathrm{H}(X^i)$. -/
def coordEntropy [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) : ℝ :=
  shannonEntropy (coordMarginal p i)

/-- Definitional unfolding of `coordEntropy`. -/
lemma coordEntropy_def [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    coordEntropy p i = shannonEntropy (coordMarginal p i) := rfl

/-- Leave-one-out Shannon entropy $\mathrm{H}(X^{-i})$. -/
def looEntropy [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) : ℝ :=
  shannonEntropy (looMarginal p i)

/-- Definitional unfolding of `looEntropy`. -/
lemma looEntropy_def [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    looEntropy p i = shannonEntropy (looMarginal p i) := rfl

/-- Conditional coordinate entropy
$\mathrm{H}(X^i \mid X^{-i}) = \mathrm{H}(X) - \mathrm{H}(X^{-i})$. -/
def condCoordEntropy [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) : ℝ :=
  shannonEntropy p - looEntropy p i

/-- Definitional unfolding of `condCoordEntropy`. -/
lemma condCoordEntropy_def [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    condCoordEntropy p i = shannonEntropy p - looEntropy p i := rfl

/-- Coordinate-to-context mutual information
$\mathrm{I}(X^i \,;\, X^{-i}) = \mathrm{H}(X^i) - \mathrm{H}(X^i \mid X^{-i})$. -/
def coordMutualInfo [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) : ℝ :=
  coordEntropy p i - condCoordEntropy p i

/-- Definitional unfolding of `coordMutualInfo`. -/
lemma coordMutualInfo_def [Fintype V] (p : (Fin d → V) → ℝ) (i : Fin d) :
    coordMutualInfo p i = coordEntropy p i - condCoordEntropy p i := rfl

/-- Total correlation $\mathrm{TC}(X) = \sum_{i \in [d]} \mathrm{H}(X^i) - \mathrm{H}(X)$
(`appendix/technical.tex`, line 5). -/
def totalCorrelation [Fintype V] (p : (Fin d → V) → ℝ) : ℝ :=
  (∑ i : Fin d, coordEntropy p i) - shannonEntropy p

/-- Definitional unfolding of `totalCorrelation`. -/
lemma totalCorrelation_def [Fintype V] (p : (Fin d → V) → ℝ) :
    totalCorrelation p = (∑ i : Fin d, coordEntropy p i) - shannonEntropy p := rfl

/-- Dual total correlation
$\mathrm{DTC}(X) = \mathrm{H}(X) - \sum_{i \in [d]} \mathrm{H}(X^i \mid X^{-i})$
(`introduction.tex` Eq. (1), `appendix/technical.tex` line 5). -/
def dualTotalCorrelation [Fintype V] (p : (Fin d → V) → ℝ) : ℝ :=
  shannonEntropy p - ∑ i : Fin d, condCoordEntropy p i

/-- Definitional unfolding of `dualTotalCorrelation`. -/
lemma dualTotalCorrelation_def [Fintype V] (p : (Fin d → V) → ℝ) :
    dualTotalCorrelation p = shannonEntropy p - ∑ i : Fin d, condCoordEntropy p i := rfl

/-- **Proposition 5(i) (`\label{prop:it-results}`, `appendix/technical.tex`, line 13)**:
$\mathrm{DTC}(X) + \mathrm{TC}(X) = \sum_{i \in [d]} \mathrm{I}(X^i \,;\, X^{-i})$. -/
theorem prop_it_results_i [Fintype V] (p : (Fin d → V) → ℝ) :
    dualTotalCorrelation p + totalCorrelation p = ∑ i : Fin d, coordMutualInfo p i := by
  simp only [dualTotalCorrelation, totalCorrelation, coordMutualInfo, sum_sub_distrib]
  ring

/-- Conditional coordinate entropy expressed directly in terms of leave-one-out conditional
probabilities:
$\mathrm{H}(X^i \mid X^{-i}) =
-\sum_{x \in \mathcal{V}^d} p(x) \log \Pr(X^i = x^i \mid X^{-i} = x^{-i})$. -/
theorem condCoordEntropy_eq_neg_sum_mul_log_looCondProb [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (i : Fin d) :
    condCoordEntropy p i =
      -∑ x : Fin d → V, p x * Real.log (looCondProb p i (eraseCoord x i) (x i)) := by
  have hloo : looEntropy p i =
      -∑ x : Fin d → V, p x * Real.log (looMarginal p i (eraseCoord x i)) := by
    rw [looEntropy, shannonEntropy, sum_equivCoordSplit i]
    congr 1
    refine sum_congr rfl fun xMinus _ ↦ ?_
    simp only [eraseCoord_insertCoord, ← sum_mul, ← looMarginal_def]
  rw [condCoordEntropy, hloo, shannonEntropy, sub_neg_eq_add,
    ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
  · simp [← hx0]
  · have hmarg_pos : 0 < looMarginal p i (eraseCoord x i) :=
      lt_of_lt_of_le hx_pos (le_looMarginal hp x i)
    rw [looCondProb_def, insertCoord_eraseCoord_self, Real.log_div hx_pos.ne' hmarg_pos.ne']
    ring

/-- Conditional coordinate entropy is nonnegative for any nonnegative distribution $p$. -/
theorem condCoordEntropy_nonneg [Fintype V] {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin d) : 0 ≤ condCoordEntropy p i := by
  rw [condCoordEntropy_eq_neg_sum_mul_log_looCondProb hp i, neg_nonneg]
  refine sum_nonpos fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
  · simp [← hx0]
  · have hmarg_pos : 0 < looMarginal p i (eraseCoord x i) :=
      lt_of_lt_of_le hx_pos (le_looMarginal hp x i)
    have hcond_pos : 0 < looCondProb p i (eraseCoord x i) (x i) := by
      rw [looCondProb_def, insertCoord_eraseCoord_self]; exact div_pos hx_pos hmarg_pos
    have hcond_le : looCondProb p i (eraseCoord x i) (x i) ≤ 1 := by
      rw [looCondProb_def, insertCoord_eraseCoord_self, div_le_one hmarg_pos]
      exact le_looMarginal hp x i
    exact mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hcond_pos.le hcond_le)

/-- Conditioning reduces entropy: $\mathrm{H}(X^i \mid X^{-i}) \le \mathrm{H}(X^i)$ for any
probability distribution $p$ on $\mathcal{V}^d$. -/
theorem condCoordEntropy_le_coordEntropy [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) (i : Fin d) :
    condCoordEntropy p i ≤ coordEntropy p i := by
  let q : (Fin d → V) → ℝ := fun x ↦ looMarginal p i (eraseCoord x i) * coordMarginal p i (x i)
  have hq_sum : ∑ x : Fin d → V, q x = 1 := by
    dsimp [q]
    rw [sum_equivCoordSplit i]
    simp only [eraseCoord_insertCoord, insertCoord_same, ← mul_sum, sum_coordMarginal, hsum,
      mul_one, sum_looMarginal]
  have hkl_sum : ∑ x : Fin d → V, klTerm (p x) (q x) =
      coordEntropy p i - condCoordEntropy p i := by
    have hpt : ∀ x : Fin d → V, klTerm (p x) (q x) =
        p x * Real.log (p x) - p x * Real.log (looMarginal p i (eraseCoord x i)) -
          p x * Real.log (coordMarginal p i (x i)) - p x + q x := by
      intro x
      rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
      · by_cases hq0 : q x = 0
        · rw [klTerm_def]; simp [← hx0, hq0]
        · rw [klTerm_eq_of_ne_zero _ hq0, ← hx0]; ring
      · have hloo_pos : 0 < looMarginal p i (eraseCoord x i) :=
          lt_of_lt_of_le hx_pos (le_looMarginal hp x i)
        have hcoord_pos : 0 < coordMarginal p i (x i) :=
          lt_of_lt_of_le hx_pos (le_coordMarginal hp x i)
        have hq_pos : 0 < q x := mul_pos hloo_pos hcoord_pos
        rw [klTerm_eq_of_ne_zero _ hq_pos.ne', Real.log_div hx_pos.ne' hq_pos.ne']
        dsimp [q]
        rw [Real.log_mul hloo_pos.ne' hcoord_pos.ne']; ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, hsum, hq_sum]
    have hloo : ∑ x : Fin d → V, p x * Real.log (looMarginal p i (eraseCoord x i)) =
        -looEntropy p i := by
      rw [looEntropy, shannonEntropy, neg_neg, sum_equivCoordSplit i]
      refine sum_congr rfl fun xMinus _ ↦ ?_
      simp only [eraseCoord_insertCoord, ← sum_mul, ← looMarginal_def]
    have hcoord : ∑ x : Fin d → V, p x * Real.log (coordMarginal p i (x i)) =
        -coordEntropy p i := by
      rw [coordEntropy, shannonEntropy, neg_neg, sum_equivCoordSplit i, sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]
    rw [hloo, hcoord, condCoordEntropy, shannonEntropy]; ring
  have hkl_nn : 0 ≤ ∑ x : Fin d → V, klTerm (p x) (q x) := by
    refine sum_nonneg fun x _ ↦ ?_
    have hq_nn : 0 ≤ q x :=
      mul_nonneg (looMarginal_nonneg hp i (eraseCoord x i)) (coordMarginal_nonneg hp i (x i))
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · have hpx0 : p x = 0 := by
        by_contra hne
        have hx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hne)
        have hq_pos : 0 < q x :=
          mul_pos (lt_of_lt_of_le hx_pos (le_looMarginal hp x i))
            (lt_of_lt_of_le hx_pos (le_coordMarginal hp x i))
        linarith
      rw [klTerm_def]; simp [hpx0, ← hq0]
    · exact klTerm_nonneg (hp x) hq_pos
  linarith

theorem coordMutualInfo_nonneg [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) (i : Fin d) :
    0 ≤ coordMutualInfo p i :=
  sub_nonneg.mpr (condCoordEntropy_le_coordEntropy hp hsum i)

/-- **Uniform entropy bound (`introduction.tex`, line 42)**: for any probability distribution $p$
on a finite nonempty type $\alpha$, $\mathrm{H}(p) \le \log |\alpha|$. -/
theorem shannonEntropy_le_log_card [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) :
    shannonEntropy p ≤ Real.log (Fintype.card α) := by
  have hcard_pos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : 0 < (Fintype.card α : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hkl_nn : 0 ≤ ∑ x : α, klTerm (p x) (Fintype.card α : ℝ)⁻¹ :=
    sum_nonneg fun x _ ↦ klTerm_nonneg (hp x) hinv_pos
  have hkl_eq : ∑ x : α, klTerm (p x) (Fintype.card α : ℝ)⁻¹ =
      Real.log (Fintype.card α) - shannonEntropy p := by
    have hpt : ∀ x : α, klTerm (p x) (Fintype.card α : ℝ)⁻¹ =
        p x * Real.log (p x) + p x * Real.log (Fintype.card α) - p x +
          (Fintype.card α : ℝ)⁻¹ := by
      intro x
      rw [klTerm_eq_of_ne_zero _ hinv_pos.ne']
      rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
      · simp [← hx0]
      · rw [Real.log_div hx_pos.ne' hinv_pos.ne', Real.log_inv]; ring
    rw [shannonEntropy]
    simp_rw [hpt]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, hsum,
      sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    ring
  linarith

/-- For any probability distribution $p$ on $I \to V$,
$\mathrm{H}(p) \le |I| \log |V|$. -/
theorem shannonEntropy_le_card_mul_log {I : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] {p : (I → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : I → V, p x = 1) :
    shannonEntropy p ≤ (Fintype.card I : ℝ) * Real.log (Fintype.card V) := by
  refine (shannonEntropy_le_log_card hp hsum).trans ?_
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

/-- **Dual total correlation upper bound (`introduction.tex`, line 42)**:
$\mathrm{DTC}(p) \le \mathrm{H}(p) \le d \log |\mathcal{V}|$. -/
theorem dualTotalCorrelation_le_shannonEntropy [Fintype V] [Nonempty V]
    {p : (Fin d → V) → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) :
    dualTotalCorrelation p ≤ shannonEntropy p ∧
      shannonEntropy p ≤ (d : ℝ) * Real.log (Fintype.card V) := by
  refine ⟨?_, ?_⟩
  · rw [dualTotalCorrelation]
    linarith [sum_nonneg (fun i (_ : i ∈ univ) ↦ condCoordEntropy_nonneg hp i)]
  · simpa using shannonEntropy_le_card_mul_log hp hsum

/-- **Nonnegativity of total correlation**: $\mathrm{TC}(p) \ge 0$ for any probability
distribution $p$ on $\mathcal{V}^d$. -/
theorem totalCorrelation_nonneg [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin d → V, p x = 1) :
    0 ≤ totalCorrelation p := by
  let q : (Fin d → V) → ℝ := fun x ↦ ∏ i : Fin d, coordMarginal p i (x i)
  have hq_sum : ∑ x : Fin d → V, q x = 1 := by
    dsimp [q]; rw [← Fintype.prod_sum]
    simp_rw [sum_coordMarginal, hsum, prod_const_one]
  have hkl_sum : ∑ x : Fin d → V, klTerm (p x) (q x) = totalCorrelation p := by
    have hpt : ∀ x : Fin d → V, klTerm (p x) (q x) =
        p x * Real.log (p x) -
          (∑ i : Fin d, p x * Real.log (coordMarginal p i (x i))) - p x + q x := by
      intro x
      rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
      · by_cases hq0 : q x = 0
        · rw [klTerm_def]; simp [← hx0, hq0]
        · rw [klTerm_eq_of_ne_zero _ hq0, ← hx0]; simp
      · have hcoord_pos : ∀ i : Fin d, 0 < coordMarginal p i (x i) :=
          fun i ↦ lt_of_lt_of_le hx_pos (le_coordMarginal hp x i)
        have hq_pos : 0 < q x := prod_pos fun i _ ↦ hcoord_pos i
        rw [klTerm_eq_of_ne_zero _ hq_pos.ne', Real.log_div hx_pos.ne' hq_pos.ne']
        dsimp [q]
        rw [Real.log_prod (fun i _ ↦ (hcoord_pos i).ne'), mul_sub, mul_sum]
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, hsum, hq_sum]
    rw [sum_comm (s := univ) (t := univ)]
    have hcoord : ∀ i : Fin d,
        ∑ x : Fin d → V, p x * Real.log (coordMarginal p i (x i)) = -coordEntropy p i := by
      intro i
      rw [coordEntropy, shannonEntropy, neg_neg, sum_equivCoordSplit i, sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]
    simp_rw [hcoord, sum_neg_distrib, totalCorrelation, shannonEntropy]; ring
  rw [← hkl_sum]
  refine sum_nonneg fun x _ ↦ ?_
  have hq_nn : 0 ≤ q x := prod_nonneg fun i _ ↦ coordMarginal_nonneg hp i (x i)
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hpx0 : p x = 0 := by
      by_contra hne
      have hx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hne)
      have hq_pos : 0 < q x :=
        prod_pos fun i _ ↦ lt_of_lt_of_le hx_pos (le_coordMarginal hp x i)
      linarith
    rw [klTerm_def]; simp [hpx0, ← hq0]
  · exact klTerm_nonneg (hp x) hq_pos

end InformationQuantities

/-! ### 2. Two-Time Mutual Information and Proposition 5 -/

section TwoTimeMutualInfo

variable {d : ℕ} {V : Type*}

/-- Marginal distribution of $X_t^i$ induced by a context marginal
$p_v^{-i} : (\{j : \mathrm{Fin}\, d // j \neq i\} \to V) \to \mathbb{R}$ and conditional
distribution $p_{t \mid v}^i : (\{j : \mathrm{Fin}\, d // j \neq i\} \to V) \to V \to \mathbb{R}$:
$p_t^i(a) = \sum_{x_v^{-i}} p_v^{-i}(x_v^{-i}) p_{t \mid v}^i(x_v^{-i}, a)$. -/
def twoTimeCoordMarginal [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) (a : V) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus * pCond xMinus a

/-- Definitional unfolding of `twoTimeCoordMarginal`. -/
lemma twoTimeCoordMarginal_def [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) (a : V) :
    twoTimeCoordMarginal pV pCond a =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus * pCond xMinus a := rfl

/-- Two-time conditional entropy $\mathrm{H}(X_t^i \mid X_v^{-i}) =
-\sum_{x_v^{-i}, a} p_v^{-i}(x_v^{-i}) p_{t \mid v}^i(x_v^{-i}, a)
\log p_{t \mid v}^i(x_v^{-i}, a)$. -/
def twoTimeCondEntropy [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) : ℝ :=
  -∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
    pV xMinus * pCond xMinus a * Real.log (pCond xMinus a)

/-- Definitional unfolding of `twoTimeCondEntropy`. -/
lemma twoTimeCondEntropy_def [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) :
    twoTimeCondEntropy pV pCond =
      -∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
        pV xMinus * pCond xMinus a * Real.log (pCond xMinus a) := rfl

/-- Two-time mutual information
$\mathrm{I}(X_t^i \,;\, X_v^{-i}) = \mathrm{H}(X_t^i) - \mathrm{H}(X_t^i \mid X_v^{-i})$
(`appendix/proofs_tech.tex`, line 10). -/
def twoTimeMutualInfo [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) : ℝ :=
  shannonEntropy (twoTimeCoordMarginal pV pCond) - twoTimeCondEntropy pV pCond

/-- Definitional unfolding of `twoTimeMutualInfo`. -/
lemma twoTimeMutualInfo_def [Fintype V] {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) :
    twoTimeMutualInfo pV pCond =
      shannonEntropy (twoTimeCoordMarginal pV pCond) - twoTimeCondEntropy pV pCond := rfl

/-- Log-ratio representation of two-time mutual information:
$\mathrm{I}(X_t^i \,;\, X_v^{-i}) =
\sum_{x_v^{-i}, a} p_v^{-i}(x_v^{-i}) p_{t \mid v}^i(x_v^{-i}, a)
\log \frac{p_{t \mid v}^i(x_v^{-i}, a)}{p_t^i(a)}$. -/
theorem twoTimeMutualInfo_eq_sum_mul_log_div [Fintype V] {i : Fin d}
    {pV : ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpV : ∀ xMinus, 0 ≤ pV xMinus) (hpCond : ∀ xMinus a, 0 ≤ pCond xMinus a) :
    twoTimeMutualInfo pV pCond =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
        pV xMinus * pCond xMinus a *
          Real.log (pCond xMinus a / twoTimeCoordMarginal pV pCond a) := by
  rw [twoTimeMutualInfo, shannonEntropy, twoTimeCondEntropy, sub_neg_eq_add]
  have h1 : -∑ a : V, twoTimeCoordMarginal pV pCond a *
        Real.log (twoTimeCoordMarginal pV pCond a) =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
        -(pV xMinus * pCond xMinus a * Real.log (twoTimeCoordMarginal pV pCond a)) := by
    simp_rw [twoTimeCoordMarginal_def, sum_mul]
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun xMinus _ ↦ (sum_neg_distrib _).symm
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun xMinus _ ↦ sum_add_distrib.symm.trans (sum_congr rfl fun a _ ↦ ?_)
  rcases eq_or_lt_of_le (hpV xMinus) with h0 | hV_pos
  · simp [← h0]
  · rcases eq_or_lt_of_le (hpCond xMinus a) with hc0 | hC_pos
    · simp [← hc0]
    · have hmarg_pos : 0 < twoTimeCoordMarginal pV pCond a :=
        lt_of_lt_of_le (mul_pos hV_pos hC_pos)
          (single_le_sum (fun y _ ↦ mul_nonneg (hpV y) (hpCond y a)) (mem_univ xMinus))
      rw [Real.log_div hC_pos.ne' hmarg_pos.ne']; ring

/-- Total derivative of $-\sum_{x} f(t, x) \log f(t, x)$ when $\sum_x f'(t, x) = 0$. -/
private lemma hasDerivAt_neg_sum_mul_log {α : Type*} [Fintype α]
    {f : ℝ → α → ℝ} {f' : α → ℝ} {t : ℝ}
    (hpos : ∀ x : α, 0 < f t x)
    (hf : ∀ x : α, HasDerivAt (fun s ↦ f s x) (f' x) t)
    (hsum0 : ∑ x : α, f' x = 0) :
    HasDerivAt (fun s ↦ -∑ x : α, f s x * Real.log (f s x))
      (-∑ x : α, f' x * Real.log (f t x)) t := by
  have hterm : ∀ x ∈ (univ : Finset α),
      HasDerivAt (fun s ↦ f s x * Real.log (f s x)) (f' x * Real.log (f t x) + f' x) t := by
    intro x _
    have hmul : HasDerivAt (fun s ↦ f s x * Real.log (f s x))
        (f' x * Real.log (f t x) + f t x * (f' x / f t x)) t :=
      (hf x).mul ((hf x).log (hpos x).ne')
    convert hmul using 1
    field_simp [(hpos x).ne']
  have hneg : HasDerivAt (fun s ↦ -∑ x : α, f s x * Real.log (f s x))
      (-∑ x : α, (f' x * Real.log (f t x) + f' x)) t :=
    (HasDerivAt.fun_sum hterm).neg
  convert hneg using 1
  rw [sum_add_distrib, hsum0, add_zero]

/-- Adjoint identity for any finite matrix $Q$:
$\sum_x (\sum_y p(y) Q(y, x)) g(x) = \sum_y p(y) (\sum_x Q(y, x) g(x))$. -/
private lemma sum_sum_mul_matrix_mul {α : Type*} [Fintype α]
    (p : α → ℝ) (Q : Matrix α α ℝ) (g : α → ℝ) :
    ∑ x : α, (∑ y : α, p y * Q y x) * g x =
      ∑ y : α, p y * ∑ x : α, Q y x * g x := by
  simp_rw [sum_mul, mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum]

/-- Action of a 1D rate matrix `coordRateMatrix qtok` on a function $f : V \to \mathbb{R}$. -/
theorem sum_coordRateMatrix_mul [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (a : V) (f : V → ℝ) :
    ∑ b : V, coordRateMatrix qtok a b * f b = ∑ b : V, qtok a b * (f b - f a) := by
  rw [← add_sum_erase univ (fun b ↦ coordRateMatrix qtok a b * f b) (mem_univ a),
    ← add_sum_erase univ (fun b ↦ qtok a b * (f b - f a)) (mem_univ a)]
  simp only [coordRateMatrix_diag, sub_self, mul_zero, zero_add]
  have hoff : ∑ b ∈ univ.erase a, coordRateMatrix qtok a b * f b =
      ∑ b ∈ univ.erase a, qtok a b * f b :=
    sum_congr rfl fun b hb ↦ by rw [coordRateMatrix_offDiag qtok (ne_of_mem_erase hb).symm]
  rw [hoff]; simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]; ring

theorem sum_coordRateMatrix_row [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) (a : V) :
    ∑ b : V, coordRateMatrix qtok a b = 0 := by
  simpa using sum_coordRateMatrix_mul qtok a (fun _ ↦ 1)

/-- Action of the $d$-coordinate product rate matrix `productRateMatrix d qtok` on any function
$f : (\mathrm{Fin}\, d \to V) \to \mathbb{R}$. -/
theorem sum_productRateMatrix_mul [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (x : Fin d → V) (f : (Fin d → V) → ℝ) :
    ∑ y : Fin d → V, productRateMatrix d qtok x y * f y =
      ∑ i : Fin d, ∑ b : V, qtok (x i) b * (f (updateCoord x i b) - f x) := by
  rw [← add_sum_erase univ (fun y ↦ productRateMatrix d qtok x y * f y) (mem_univ x),
    productRateMatrix_diag, sum_ne_productRateMatrix_mul]
  have hrhs : (∑ i : Fin d, ∑ b : V, qtok (x i) b * (f (updateCoord x i b) - f x)) =
      ∑ i : Fin d, ∑ b ∈ univ.erase (x i), qtok (x i) b * (f (updateCoord x i b) - f x) :=
    sum_congr rfl fun i _ ↦ by
      rw [← add_sum_erase univ (fun b ↦ qtok (x i) b * (f (updateCoord x i b) - f x))
        (mem_univ (x i)), updateCoord_self, sub_self, mul_zero, zero_add]
  rw [hrhs]; simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]; ring

theorem sum_productRateMatrix_row [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (x : Fin d → V) :
    ∑ y : Fin d → V, productRateMatrix d qtok x y = 0 := by
  simpa using sum_productRateMatrix_mul qtok x (fun _ ↦ 1)

/-- The $(d - 1)$-coordinate product forward rate matrix $Q_v^{-i}$ on $\mathcal{V}^{d-1}$
(`{j : Fin d // j ≠ i} → V`) acting independently on each coordinate $j \neq i$ with
single-coordinate rate matrix `coordRateMatrix qtok`. -/
def looProductRateMatrix [Fintype V] [DecidableEq V] (i : Fin d) (qtok : Matrix V V ℝ) :
    Matrix ({j : Fin d // j ≠ i} → V) ({j : Fin d // j ≠ i} → V) ℝ :=
  Matrix.of fun xMinus yMinus ↦
    if xMinus = yMinus then
      -∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j), qtok (xMinus j) b
    else
      ∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j),
        if yMinus = updateEraseCoord xMinus j b then qtok (xMinus j) b else 0

/-- Definitional unfolding of `looProductRateMatrix`. -/
lemma looProductRateMatrix_def [Fintype V] [DecidableEq V] (i : Fin d) (qtok : Matrix V V ℝ) :
    looProductRateMatrix i qtok = Matrix.of fun xMinus yMinus ↦
      if xMinus = yMinus then
        -∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j), qtok (xMinus j) b
      else
        ∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j),
          if yMinus = updateEraseCoord xMinus j b then qtok (xMinus j) b else 0 := rfl

/-- Action of the $(d - 1)$-coordinate product rate matrix `looProductRateMatrix i qtok` on any
function $f : (\{j : \mathrm{Fin}\, d // j \neq i\} \to V) \to \mathbb{R}$. -/
theorem sum_looProductRateMatrix_mul [Fintype V] [DecidableEq V] (i : Fin d)
    (qtok : Matrix V V ℝ) (xMinus : {j : Fin d // j ≠ i} → V)
    (f : ({j : Fin d // j ≠ i} → V) → ℝ) :
    ∑ yMinus : {j : Fin d // j ≠ i} → V,
      looProductRateMatrix i qtok xMinus yMinus * f yMinus =
    ∑ j : {j : Fin d // j ≠ i}, ∑ b : V,
      qtok (xMinus j) b * (f (updateEraseCoord xMinus j b) - f xMinus) := by
  rw [← add_sum_erase univ
    (fun yMinus ↦ looProductRateMatrix i qtok xMinus yMinus * f yMinus) (mem_univ xMinus)]
  have hdiag : looProductRateMatrix i qtok xMinus xMinus * f xMinus =
      -(∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j), qtok (xMinus j) b) *
        f xMinus := by simp [looProductRateMatrix]
  have hoff : ∑ yMinus ∈ univ.erase xMinus,
        looProductRateMatrix i qtok xMinus yMinus * f yMinus =
      ∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j),
        qtok (xMinus j) b * f (updateEraseCoord xMinus j b) := by
    have h1 : ∀ yMinus ∈ univ.erase xMinus,
        looProductRateMatrix i qtok xMinus yMinus * f yMinus =
          ∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j),
            (if yMinus = updateEraseCoord xMinus j b then
              qtok (xMinus j) b * f yMinus else 0) := by
      intro yMinus hy
      have hne : xMinus ≠ yMinus := (ne_of_mem_erase hy).symm
      simp only [looProductRateMatrix, Matrix.of_apply, ite_eq_right hne, sum_mul]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_comm.trans (sum_congr rfl fun b hb ↦ ?_)
    have hmem : updateEraseCoord xMinus j b ∈ univ.erase xMinus := by
      rw [mem_erase]
      refine ⟨fun heq ↦ ne_of_mem_erase hb ?_, mem_univ _⟩
      simpa using congrFun heq j
    rw [sum_ite_eq' (univ.erase xMinus) (updateEraseCoord xMinus j b)
      (fun yMinus ↦ qtok (xMinus j) b * f yMinus), ite_eq_left hmem]
  rw [hdiag, hoff]
  have hrhs : (∑ j : {j : Fin d // j ≠ i}, ∑ b : V,
        qtok (xMinus j) b * (f (updateEraseCoord xMinus j b) - f xMinus)) =
      ∑ j : {j : Fin d // j ≠ i}, ∑ b ∈ univ.erase (xMinus j),
        qtok (xMinus j) b * (f (updateEraseCoord xMinus j b) - f xMinus) :=
    sum_congr rfl fun j _ ↦ by
      rw [← add_sum_erase univ
        (fun b ↦ qtok (xMinus j) b * (f (updateEraseCoord xMinus j b) - f xMinus))
        (mem_univ (xMinus j)), updateEraseCoord_self, sub_self, mul_zero, zero_add]
  rw [hrhs]; simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]; ring

theorem sum_looProductRateMatrix_row [Fintype V] [DecidableEq V] (i : Fin d)
    (qtok : Matrix V V ℝ) (xMinus : {j : Fin d // j ≠ i} → V) :
    ∑ yMinus : {j : Fin d // j ≠ i} → V, looProductRateMatrix i qtok xMinus yMinus = 0 := by
  simpa using sum_looProductRateMatrix_mul i qtok xMinus (fun _ ↦ 1)

/-- The $v$-partial derivative functional
$\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$
(Proposition 5(ii), `appendix/technical.tex` line 16 and `appendix/proofs_main.tex` line 276). -/
def miPartialDerivV [Fintype V] {i : Fin d} (qtokV : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
    ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
      qtokV (xMinus j) b * pCond xMinus a *
        Real.log (pCond (updateEraseCoord xMinus j b) a / pCond xMinus a)

/-- Definitional unfolding of `miPartialDerivV`. -/
lemma miPartialDerivV_def [Fintype V] {i : Fin d} (qtokV : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) :
    miPartialDerivV qtokV pV pCond =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
          qtokV (xMinus j) b * pCond xMinus a *
            Real.log (pCond (updateEraseCoord xMinus j b) a / pCond xMinus a) := rfl

/-- **Proposition 5(ii), generator action representation (`appendix/technical.tex`, line 16)**:
$\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) =
\mathbb{E}_{x_t^i, x_v^{-i}} \left[\left(Q_v^{-i} \log \Pr(X_t^i = x_t^i \mid \cdot)\right)
(x_v^{-i})\right]$. -/
theorem miPartialDerivV_eq_sum_looProductRateMatrix [Fintype V] [DecidableEq V] {i : Fin d}
    (qtokV : Matrix V V ℝ) (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ} (hpCond : ∀ xMinus a, 0 < pCond xMinus a) :
    miPartialDerivV qtokV pV pCond =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
        pV xMinus * pCond xMinus a *
          ∑ yMinus : {j : Fin d // j ≠ i} → V,
            looProductRateMatrix i qtokV xMinus yMinus * Real.log (pCond yMinus a) := by
  rw [miPartialDerivV]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  simp_rw [sum_looProductRateMatrix_mul i qtokV xMinus (fun yMinus ↦ Real.log (pCond yMinus _)),
    mul_assoc, ← mul_sum]
  congr 1; rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  simp_rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Real.log_div (hpCond (updateEraseCoord xMinus j b) a).ne' (hpCond xMinus a).ne']; ring

/-- **Proposition 5(ii), KL-divergence representation (`appendix/proofs_main.tex`, line 276)**:
for $r(a) = \frac{p_{t \mid v}^i(x_v^{-i}, a)}{p_{t \mid v}^i(x_v^{-i} \odot_j b, a)}$,
$\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) =
-\sum_{x_v^{-i}} p_v^{-i}(x_v^{-i}) \sum_{j \neq i} \sum_{a, b \in V}
\mathcal{Q}_v(x_v^j, b) \, p_{t \mid v}^i(x_v^{-i} \odot_j b, a)
\left[r(a) \log r(a) - r(a) + 1\right]$. -/
theorem miPartialDerivV_eq_neg_sum_kl [Fintype V] {i : Fin d}
    (qtokV : Matrix V V ℝ) (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a) (hsumCond : ∀ xMinus, ∑ a : V, pCond xMinus a = 1) :
    miPartialDerivV qtokV pV pCond =
      -∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
          qtokV (xMinus j) b *
            klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) := by
  rw [miPartialDerivV, ← sum_neg_distrib]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  rw [← mul_neg, ← sum_neg_distrib]; congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm (s := univ) (t := univ),
    sum_comm (s := univ) (t := univ) (f := fun a b ↦
      qtokV (xMinus j) b * klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp_rw [mul_assoc, ← mul_sum, ← mul_neg]; congr 1
  have hpt : ∀ a : V,
      pCond xMinus a * Real.log (pCond (updateEraseCoord xMinus j b) a / pCond xMinus a) =
        -klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) -
          pCond xMinus a + pCond (updateEraseCoord xMinus j b) a := by
    intro a
    have h1 := (hpCond xMinus a).ne'
    have h2 := (hpCond (updateEraseCoord xMinus j b) a).ne'
    rw [klTerm_eq_of_ne_zero _ h2, Real.log_div h2 h1, Real.log_div h1 h2]; ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib, hsumCond, sum_neg_distrib]; ring

/-- Nonpositivity of $\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$
(`appendix/proofs_main.tex`, line 276). -/
theorem miPartialDerivV_nonpos [Fintype V] {i : Fin d}
    {qtokV : Matrix V V ℝ} (hq : ∀ a b : V, a ≠ b → 0 ≤ qtokV a b)
    {pV : ({j : Fin d // j ≠ i} → V) → ℝ} (hpV : ∀ xMinus, 0 ≤ pV xMinus)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a) (hsumCond : ∀ xMinus, ∑ a : V, pCond xMinus a = 1) :
    miPartialDerivV qtokV pV pCond ≤ 0 := by
  rw [miPartialDerivV_eq_neg_sum_kl qtokV pV hpCond hsumCond, neg_nonpos]
  refine sum_nonneg fun xMinus _ ↦ mul_nonneg (hpV xMinus) ?_
  refine sum_nonneg fun j _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_
  by_cases hjb : xMinus j = b
  · rw [← hjb, updateEraseCoord_self, klTerm_self, mul_zero]
  · exact mul_nonneg (hq (xMinus j) b hjb)
      (klTerm_nonneg (hpCond xMinus a).le (hpCond (updateEraseCoord xMinus j b) a))

/-- **Proposition 5(ii), `HasDerivAt` theorem (`\label{prop:it-results}`,
`appendix/technical.tex` line 16, `appendix/proofs_tech.tex` line 7)**:
when the joint distribution $v' \mapsto p_{v'}^{-i}(x^{-i}) p_{t \mid v'}^i(x^{-i}, a)$ of
$(X_v^{-i}, X_t^i)$ evolves with respect to $v'$ under the Kolmogorov forward equation of the
$(d - 1)$-coordinate product generator `looProductRateMatrix i qtokV`, the $v$-derivative of
$\mathrm{I}(X_t^i \,;\, X_v^{-i})$ at $v$ equals `miPartialDerivV qtokV (pV v) (pCond v)`. -/
theorem prop_it_results_ii [Fintype V] [DecidableEq V] {i : Fin d} (qtokV : Matrix V V ℝ)
    {pV : ℝ → ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ} {v : ℝ}
    (hpV : ∀ xMinus, 0 < pV v xMinus) (hpCond : ∀ xMinus a, 0 < pCond v xMinus a)
    (hsumCond : ∀ v' xMinus, ∑ a : V, pCond v' xMinus a = 1)
    (hkolm : ∀ xMinus a,
      HasDerivAt (fun v' ↦ pV v' xMinus * pCond v' xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          pV v yMinus * pCond v yMinus a *
            looProductRateMatrix i qtokV yMinus xMinus) v) :
    HasDerivAt (fun v' ↦ twoTimeCondEntropy (pV v') (pCond v'))
      (-miPartialDerivV qtokV (pV v) (pCond v)) v ∧
    HasDerivAt (fun v' ↦ twoTimeMutualInfo (pV v') (pCond v'))
      (miPartialDerivV qtokV (pV v) (pCond v)) v := by
  have hpV_deriv : ∀ xMinus,
      HasDerivAt (fun v' ↦ pV v' xMinus)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          pV v yMinus * looProductRateMatrix i qtokV yMinus xMinus) v := by
    intro xMinus
    have hfun : (fun v' ↦ pV v' xMinus) =
        fun v' ↦ ∑ a : V, pV v' xMinus * pCond v' xMinus a := by
      ext v'; rw [← mul_sum, hsumCond, mul_one]
    rw [hfun]
    convert HasDerivAt.fun_sum (fun a (_ : a ∈ univ) ↦ hkolm xMinus a) using 1
    rw [sum_comm]
    refine sum_congr rfl fun yMinus _ ↦ ?_
    simp_rw [mul_right_comm (pV v yMinus) (pCond v yMinus _)
      (looProductRateMatrix i qtokV yMinus xMinus), ← mul_sum, hsumCond, mul_one]
  have hmarg_deriv : ∀ a : V,
      HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a) 0 v := by
    intro a
    have hhd : HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a)
        (∑ xMinus, ∑ yMinus,
          pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) v :=
      HasDerivAt.fun_sum (fun xMinus (_ : xMinus ∈ univ) ↦ hkolm xMinus a)
    convert hhd using 1
    rw [sum_comm]
    have h0 : ∀ yMinus : {j : Fin d // j ≠ i} → V,
        ∑ xMinus : {j : Fin d // j ≠ i} → V,
          pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus = 0 :=
      fun yMinus ↦ by rw [← mul_sum, sum_looProductRateMatrix_row, mul_zero]
    simp_rw [h0, sum_const_zero]
  have hent_t : HasDerivAt
      (fun v' ↦ shannonEntropy (twoTimeCoordMarginal (pV v') (pCond v'))) 0 v := by
    have hterm : ∀ a ∈ (univ : Finset V),
        HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a *
          Real.log (twoTimeCoordMarginal (pV v') (pCond v') a)) 0 v := by
      intro a _
      have hpos_a : 0 < twoTimeCoordMarginal (pV v) (pCond v) a := by
        have : Nonempty V := ⟨a⟩
        obtain ⟨x0⟩ : Nonempty ({j : Fin d // j ≠ i} → V) := inferInstance
        exact lt_of_lt_of_le (mul_pos (hpV x0) (hpCond x0 a))
          (single_le_sum (fun yMinus _ ↦ (mul_pos (hpV yMinus) (hpCond yMinus a)).le)
            (mem_univ x0))
      have hmul : HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a *
          Real.log (twoTimeCoordMarginal (pV v') (pCond v') a)) _ v :=
        (hmarg_deriv a).mul ((hmarg_deriv a).log hpos_a.ne')
      convert hmul using 1; ring
    have hneg : HasDerivAt
        (fun v' ↦ shannonEntropy (twoTimeCoordMarginal (pV v') (pCond v')))
        (-∑ _a : V, (0 : ℝ)) v := (HasDerivAt.fun_sum hterm).neg
    simpa using hneg
  have hcond_v : HasDerivAt (fun v' ↦ twoTimeCondEntropy (pV v') (pCond v'))
      (-miPartialDerivV qtokV (pV v) (pCond v)) v := by
    have hrow : ∀ xMinus ∈ (univ : Finset ({j : Fin d // j ≠ i} → V)),
        HasDerivAt (fun v' ↦ ∑ a : V, pV v' xMinus * pCond v' xMinus a *
          Real.log (pCond v' xMinus a))
          (∑ a : V, (∑ yMinus : {j : Fin d // j ≠ i} → V,
            pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) *
            Real.log (pCond v xMinus a)) v := by
      intro xMinus _
      have hcell : ∀ a ∈ (univ : Finset V),
          HasDerivAt (fun v' ↦ pV v' xMinus * pCond v' xMinus a *
            Real.log (pCond v' xMinus a))
            ((∑ yMinus, pV v yMinus * pCond v yMinus a *
              looProductRateMatrix i qtokV yMinus xMinus) * Real.log (pCond v xMinus a) +
              (∑ yMinus, pV v yMinus * pCond v yMinus a *
                looProductRateMatrix i qtokV yMinus xMinus) -
              pCond v xMinus a *
                (∑ yMinus, pV v yMinus * looProductRateMatrix i qtokV yMinus xMinus)) v := by
        intro a _
        have hCond_d : HasDerivAt (fun v' ↦ pCond v' xMinus a)
            (((∑ yMinus, pV v yMinus * pCond v yMinus a *
              looProductRateMatrix i qtokV yMinus xMinus) * pV v xMinus -
              pV v xMinus * pCond v xMinus a *
                (∑ yMinus, pV v yMinus * looProductRateMatrix i qtokV yMinus xMinus)) /
              (pV v xMinus) ^ 2) v := by
          refine ((hkolm xMinus a).div (hpV_deriv xMinus)
            (hpV xMinus).ne').congr_of_eventuallyEq ?_
          filter_upwards [(hpV_deriv xMinus).continuousAt.eventually_ne (hpV xMinus).ne']
            with v' hne
          exact (mul_div_cancel_left₀ (pCond v' xMinus a) hne).symm
        have hmul : HasDerivAt
            (fun v' ↦ pV v' xMinus * pCond v' xMinus a * Real.log (pCond v' xMinus a)) _ v :=
          (hkolm xMinus a).mul (hCond_d.log (hpCond xMinus a).ne')
        convert hmul using 1
        have hV0 := (hpV xMinus).ne'
        have hC0 := (hpCond xMinus a).ne'
        field_simp [hV0, hC0]; ring
      convert HasDerivAt.fun_sum hcell using 1
      have hsum_a : ∑ a : V, ∑ yMinus : {j : Fin d // j ≠ i} → V,
          pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus =
          ∑ yMinus : {j : Fin d // j ≠ i} → V,
            pV v yMinus * looProductRateMatrix i qtokV yMinus xMinus := by
        rw [sum_comm]
        refine sum_congr rfl fun yMinus _ ↦ ?_
        simp_rw [mul_right_comm (pV v yMinus) (pCond v yMinus _)
          (looProductRateMatrix i qtokV yMinus xMinus), ← mul_sum, hsumCond, mul_one]
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hsumCond, one_mul, hsum_a]; ring
    have hneg : HasDerivAt (fun v' ↦ twoTimeCondEntropy (pV v') (pCond v'))
        (-∑ xMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
          (∑ yMinus : {j : Fin d // j ≠ i} → V,
            pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) *
            Real.log (pCond v xMinus a)) v := (HasDerivAt.fun_sum hrow).neg
    convert hneg using 1
    rw [miPartialDerivV_eq_sum_looProductRateMatrix qtokV (pV v) hpCond]
    congr 1; rw [sum_comm (s := univ) (t := univ)]
    symm; rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun a _ ↦ ?_
    exact sum_sum_mul_matrix_mul (fun yMinus ↦ pV v yMinus * pCond v yMinus a)
      (looProductRateMatrix i qtokV) (fun xMinus ↦ Real.log (pCond v xMinus a))
  refine ⟨hcond_v, ?_⟩
  have hsub : HasDerivAt (fun v' ↦ twoTimeMutualInfo (pV v') (pCond v'))
      (0 - -miPartialDerivV qtokV (pV v) (pCond v)) v := hent_t.sub hcond_v
  simpa using hsub

/-- Time derivative functional of the single-coordinate entropy
$\frac{\partial}{\partial t} \mathrm{H}(X_t^i)$ under the single-coordinate rate matrix
$\mathcal{Q}_t$. -/
def coordEntropyDeriv [Fintype V] (qtokT : Matrix V V ℝ) (pT : V → ℝ) : ℝ :=
  -∑ a : V, pT a * ∑ b : V, qtokT a b * Real.log (pT b / pT a)

/-- Definitional unfolding of `coordEntropyDeriv`. -/
lemma coordEntropyDeriv_def [Fintype V] (qtokT : Matrix V V ℝ) (pT : V → ℝ) :
    coordEntropyDeriv qtokT pT =
      -∑ a : V, pT a * ∑ b : V, qtokT a b * Real.log (pT b / pT a) := rfl

/-- Derivative of `shannonEntropy (pT t')` under the 1D Kolmogorov forward equation of
`coordRateMatrix qtokT`. -/
theorem hasDerivAt_shannonEntropy_coord [Fintype V] [DecidableEq V]
    (qtokT : Matrix V V ℝ) {pT : ℝ → V → ℝ} {t : ℝ} (hpT : ∀ a : V, 0 < pT t a)
    (hkolm : ∀ a : V,
      HasDerivAt (fun t' ↦ pT t' a) (∑ c : V, pT t c * coordRateMatrix qtokT c a) t) :
    HasDerivAt (fun t' ↦ shannonEntropy (pT t')) (coordEntropyDeriv qtokT (pT t)) t := by
  have hsum0 : ∑ a : V, ∑ c : V, pT t c * coordRateMatrix qtokT c a = 0 := by
    rw [sum_comm]; simp_rw [← mul_sum, sum_coordRateMatrix_row, mul_zero, sum_const_zero]
  have hhd : HasDerivAt (fun t' ↦ shannonEntropy (pT t'))
      (-∑ a : V, (∑ c : V, pT t c * coordRateMatrix qtokT c a) * Real.log (pT t a)) t :=
    hasDerivAt_neg_sum_mul_log hpT hkolm hsum0
  convert hhd using 1
  rw [coordEntropyDeriv_def, sum_sum_mul_matrix_mul (pT t) (coordRateMatrix qtokT)]
  congr 1; refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_coordRateMatrix_mul]; congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Real.log_div (hpT b).ne' (hpT a).ne']

/-- The $t$-partial derivative functional
$\frac{\partial}{\partial t} \mathrm{I}(X_t^i \,;\, X_v^{-i})$
(Proposition 5(iii), `appendix/technical.tex`, line 19). -/
def miPartialDerivT [Fintype V] {i : Fin d} (qtokT : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) : ℝ :=
  coordEntropyDeriv qtokT (twoTimeCoordMarginal pV pCond) +
    ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
      ∑ a : V, pCond xMinus a * ∑ b : V, qtokT a b * Real.log (pCond xMinus b / pCond xMinus a)

/-- Definitional unfolding of `miPartialDerivT`. -/
lemma miPartialDerivT_def [Fintype V] {i : Fin d} (qtokT : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) :
    miPartialDerivT qtokT pV pCond =
      coordEntropyDeriv qtokT (twoTimeCoordMarginal pV pCond) +
        ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
          ∑ a : V, pCond xMinus a * ∑ b : V,
            qtokT a b * Real.log (pCond xMinus b / pCond xMinus a) := rfl

/-- **Proposition 5(iii), `HasDerivAt` theorem (`\label{prop:it-results}`,
`appendix/technical.tex` line 19, `appendix/proofs_tech.tex` line 8)**:
when $t' \mapsto p_{t' \mid v}^i(x_v^{-i}, a)$ evolves under the 1D Kolmogorov forward equation
$\frac{\mathrm{d}}{\mathrm{d}t'} p_{t' \mid v}^i(x_v^{-i}, a) =
\sum_{c \in V} p_{t' \mid v}^i(x_v^{-i}, c) Q_t^i(c, a)$, the $t$-derivative of
$\mathrm{I}(X_t^i \,;\, X_v^{-i})$ at $t$ equals `miPartialDerivT qtokT pV (pCond t)`. -/
theorem prop_it_results_iii [Fintype V] [DecidableEq V] {i : Fin d} (qtokT : Matrix V V ℝ)
    {pV : ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ} {t : ℝ}
    (hpV : ∀ xMinus, 0 < pV xMinus) (hpCond : ∀ xMinus a, 0 < pCond t xMinus a)
    (hkolm : ∀ xMinus a,
      HasDerivAt (fun t' ↦ pCond t' xMinus a)
        (∑ c : V, pCond t xMinus c * coordRateMatrix qtokT c a) t) :
    HasDerivAt (fun t' ↦ twoTimeCondEntropy pV (pCond t'))
      (-∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ a : V, pCond t xMinus a * ∑ b : V,
          qtokT a b * Real.log (pCond t xMinus b / pCond t xMinus a)) t ∧
    HasDerivAt (fun t' ↦ twoTimeMutualInfo pV (pCond t'))
      (miPartialDerivT qtokT pV (pCond t)) t := by
  have hcond_t : HasDerivAt (fun t' ↦ twoTimeCondEntropy pV (pCond t'))
      (-∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ a : V, pCond t xMinus a * ∑ b : V,
          qtokT a b * Real.log (pCond t xMinus b / pCond t xMinus a)) t := by
    have hrow : ∀ xMinus ∈ (univ : Finset ({j : Fin d // j ≠ i} → V)),
        HasDerivAt
          (fun t' ↦ ∑ a : V, pV xMinus * pCond t' xMinus a * Real.log (pCond t' xMinus a))
          (pV xMinus * ∑ a : V, pCond t xMinus a *
            ∑ b : V, qtokT a b * Real.log (pCond t xMinus b / pCond t xMinus a)) t := by
      intro xMinus _
      have hd := ((hasDerivAt_shannonEntropy_coord qtokT (hpCond xMinus)
        (hkolm xMinus)).neg).const_mul (pV xMinus)
      convert hd using 1
      · ext t'; simp [shannonEntropy, mul_sum, mul_assoc]
      · simp [coordEntropyDeriv]
    exact (HasDerivAt.fun_sum hrow).neg
  have hmarg_pos : ∀ a : V, 0 < twoTimeCoordMarginal pV (pCond t) a := by
    intro a
    have : Nonempty V := ⟨a⟩
    obtain ⟨x0⟩ : Nonempty ({j : Fin d // j ≠ i} → V) := inferInstance
    exact lt_of_lt_of_le (mul_pos (hpV x0) (hpCond x0 a))
      (single_le_sum (fun yMinus _ ↦ (mul_pos (hpV yMinus) (hpCond yMinus a)).le) (mem_univ x0))
  have hmarg_kolm : ∀ a : V,
      HasDerivAt (fun t' ↦ twoTimeCoordMarginal pV (pCond t') a)
        (∑ c : V, twoTimeCoordMarginal pV (pCond t) c * coordRateMatrix qtokT c a) t := by
    intro a
    have hhd : HasDerivAt (fun t' ↦ twoTimeCoordMarginal pV (pCond t') a)
        (∑ xMinus, pV xMinus * ∑ c : V, pCond t xMinus c * coordRateMatrix qtokT c a) t :=
      HasDerivAt.fun_sum
        (fun xMinus (_ : xMinus ∈ univ) ↦ (hkolm xMinus a).const_mul (pV xMinus))
    convert hhd using 1
    simp_rw [twoTimeCoordMarginal_def, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
  have hent_t := hasDerivAt_shannonEntropy_coord qtokT hmarg_pos hmarg_kolm
  refine ⟨hcond_t, ?_⟩
  have hsub : HasDerivAt (fun t' ↦ twoTimeMutualInfo pV (pCond t')) _ t := hent_t.sub hcond_t
  convert hsub using 1; rw [miPartialDerivT_def, sub_neg_eq_add]

/-- **Difference identity for `miPartialDerivT` (`appendix/proofs_main.tex`, lines 217–219)**:
when the two-time conditional distributions at $v = \ell$ and $v = t$ share the same time-$t$
marginal distribution of $X_t^i$, and $p_{t, \ell^{-i}}$ is any joint distribution of
$(X_t, X_\ell^{-i})$ with those marginals,
$\mathrm{miPartialDerivT}(\mathcal{Q}_t, p_\ell^{-i}, p_{t \mid \ell}^i) -
\mathrm{miPartialDerivT}(\mathcal{Q}_t, p_t^{-i}, p_{t \mid t}^i)$ equals the expected log-ratio
difference of `appendix/proofs_main.tex` line 218. -/
theorem miPartialDerivT_sub_eq_sum_joint [Fintype V] {i : Fin d} (qtokT : Matrix V V ℝ)
    {pT pEll : ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCondT pCondEll : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    {pJoint : (Fin d → V) → ({j : Fin d // j ≠ i} → V) → ℝ}
    (hpCondT : ∀ xMinus a, 0 < pCondT xMinus a) (hpCondEll : ∀ xMinus a, 0 < pCondEll xMinus a)
    (hmargT : ∀ x : Fin d → V,
      ∑ xEllMinus : {j : Fin d // j ≠ i} → V, pJoint x xEllMinus =
        pT (eraseCoord x i) * pCondT (eraseCoord x i) (x i))
    (hmargEll : ∀ (xEllMinus : {j : Fin d // j ≠ i} → V) (a : V),
      ∑ xTMinus : {j : Fin d // j ≠ i} → V, pJoint (insertCoord i xTMinus a) xEllMinus =
        pEll xEllMinus * pCondEll xEllMinus a) :
    miPartialDerivT qtokT pEll pCondEll - miPartialDerivT qtokT pT pCondT =
      ∑ x : Fin d → V, ∑ xEllMinus : {j : Fin d // j ≠ i} → V,
        pJoint x xEllMinus * ∑ b : V, qtokT (x i) b *
          (Real.log (pCondT (eraseCoord x i) (x i) / pCondT (eraseCoord x i) b) -
            Real.log (pCondEll xEllMinus (x i) / pCondEll xEllMinus b)) := by
  have hcoord_eq : twoTimeCoordMarginal pEll pCondEll = twoTimeCoordMarginal pT pCondT := by
    ext a; simp only [twoTimeCoordMarginal, ← hmargEll]; rw [sum_comm]
    refine sum_congr rfl fun xTMinus _ ↦ ?_
    have h := hmargT (insertCoord i xTMinus a)
    rwa [eraseCoord_insertCoord, insertCoord_same] at h
  rw [miPartialDerivT, miPartialDerivT, hcoord_eq, add_sub_add_left_eq_sub]
  have hEll : (∑ xEllMinus : {j : Fin d // j ≠ i} → V, pEll xEllMinus *
        ∑ a : V, pCondEll xEllMinus a * ∑ b : V,
          qtokT a b * Real.log (pCondEll xEllMinus b / pCondEll xEllMinus a)) =
      ∑ x : Fin d → V, ∑ xEllMinus : {j : Fin d // j ≠ i} → V,
        pJoint x xEllMinus * ∑ b : V, qtokT (x i) b *
          (-Real.log (pCondEll xEllMinus (x i) / pCondEll xEllMinus b)) := by
    refine (sum_comm.trans ?_).symm
    refine sum_congr rfl fun xEllMinus _ ↦ ?_
    rw [sum_equivCoordSplit i, sum_comm, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp_rw [insertCoord_same, ← sum_mul, hmargEll xEllMinus a, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Real.log_div (hpCondEll xEllMinus b).ne' (hpCondEll xEllMinus a).ne',
      Real.log_div (hpCondEll xEllMinus a).ne' (hpCondEll xEllMinus b).ne']; ring
  have hT : (∑ xTMinus : {j : Fin d // j ≠ i} → V, pT xTMinus *
        ∑ a : V, pCondT xTMinus a * ∑ b : V,
          qtokT a b * Real.log (pCondT xTMinus b / pCondT xTMinus a)) =
      ∑ x : Fin d → V, ∑ xEllMinus : {j : Fin d // j ≠ i} → V,
        pJoint x xEllMinus * ∑ b : V, qtokT (x i) b *
          (-Real.log (pCondT (eraseCoord x i) (x i) / pCondT (eraseCoord x i) b)) := by
    simp_rw [← sum_mul, hmargT]; rw [sum_equivCoordSplit i]
    refine sum_congr rfl fun xTMinus _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [eraseCoord_insertCoord, insertCoord_same, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Real.log_div (hpCondT xTMinus b).ne' (hpCondT xTMinus a).ne',
      Real.log_div (hpCondT xTMinus a).ne' (hpCondT xTMinus b).ne']; ring
  rw [hEll, hT, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun xEllMinus _ ↦ ?_
  simp_rw [← mul_sub, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun b _ ↦ by ring

/-- Time derivative of the joint Shannon entropy $\frac{\mathrm{d}}{\mathrm{d}v} \mathrm{H}(X_v)$
under the $d$-coordinate product rate matrix `productRateMatrix d qtokV`
(`\label{eq:ent}`, `appendix/proofs_tech.tex`, lines 18–23). -/
theorem hasDerivAt_shannonEntropy_product [Fintype V] [DecidableEq V]
    (qtokV : Matrix V V ℝ) {p : ℝ → (Fin d → V) → ℝ} {v : ℝ} (hp : ∀ x : Fin d → V, 0 < p v x)
    (hkolm : ∀ x : Fin d → V,
      HasDerivAt (fun v' ↦ p v' x)
        (∑ y : Fin d → V, p v y * productRateMatrix d qtokV y x) v) :
    HasDerivAt (fun v' ↦ shannonEntropy (p v'))
      (∑ i : Fin d, ∑ x : Fin d → V, p v x *
        ∑ b : V, qtokV (x i) b *
          Real.log (looCondProb (p v) i (eraseCoord x i) (x i) /
            looCondProb (p v) i (eraseCoord x i) b)) v := by
  have hsum0 : ∑ x : Fin d → V, ∑ y : Fin d → V, p v y * productRateMatrix d qtokV y x = 0 := by
    rw [sum_comm]; simp_rw [← mul_sum, sum_productRateMatrix_row, mul_zero, sum_const_zero]
  have hhd : HasDerivAt (fun v' ↦ shannonEntropy (p v'))
      (-∑ x : Fin d → V,
        (∑ y : Fin d → V, p v y * productRateMatrix d qtokV y x) * Real.log (p v x)) v :=
    hasDerivAt_neg_sum_mul_log hp hkolm hsum0
  convert hhd using 1
  rw [sum_sum_mul_matrix_mul (p v) (productRateMatrix d qtokV)]
  simp_rw [sum_productRateMatrix_mul]
  rw [sum_comm (s := univ) (t := univ), ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, ← mul_neg]; congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  have hloo_pos : 0 < looMarginal (p v) i (eraseCoord x i) :=
    lt_of_lt_of_le (hp x) (le_looMarginal (fun z ↦ (hp z).le) x i)
  have hdiv : looCondProb (p v) i (eraseCoord x i) (x i) /
      looCondProb (p v) i (eraseCoord x i) b = p v x / p v (updateCoord x i b) := by
    rw [looCondProb_def, looCondProb_def, insertCoord_eraseCoord_self, insertCoord_eraseCoord,
      div_div_div_cancel_right₀ hloo_pos.ne']
  rw [hdiv, Real.log_div (hp x).ne' (hp (updateCoord x i b)).ne']; ring

/-- If $p$ evolves under the $d$-coordinate product rate matrix `productRateMatrix d qtokV`, then
for every coordinate $i$, the leave-one-out marginal `looMarginal (p v') i` evolves under the
$(d - 1)$-coordinate product rate matrix `looProductRateMatrix i qtokV`. -/
theorem hasDerivAt_looMarginal_product [Fintype V] [DecidableEq V]
    (qtokV : Matrix V V ℝ) {p : ℝ → (Fin d → V) → ℝ} {v : ℝ} (i : Fin d)
    (hkolm : ∀ x : Fin d → V,
      HasDerivAt (fun v' ↦ p v' x)
        (∑ y : Fin d → V, p v y * productRateMatrix d qtokV y x) v)
    (xMinus : {j : Fin d // j ≠ i} → V) :
    HasDerivAt (fun v' ↦ looMarginal (p v') i xMinus)
      (∑ yMinus : {j : Fin d // j ≠ i} → V,
        looMarginal (p v) i yMinus * looProductRateMatrix i qtokV yMinus xMinus) v := by
  have hhd : HasDerivAt (fun v' ↦ looMarginal (p v') i xMinus)
      (∑ a : V, ∑ y : Fin d → V, p v y * productRateMatrix d qtokV y (insertCoord i xMinus a)) v :=
    HasDerivAt.fun_sum (fun a (_ : a ∈ univ) ↦ hkolm (insertCoord i xMinus a))
  convert hhd using 1
  have hchar : ∀ y : Fin d → V,
      ∑ a : V, productRateMatrix d qtokV y (insertCoord i xMinus a) =
        looProductRateMatrix i qtokV (eraseCoord y i) xMinus := by
    intro y
    let ind : ({j : Fin d // j ≠ i} → V) → ℝ := fun z ↦ if z = xMinus then 1 else 0
    have hlhs : ∑ a : V, productRateMatrix d qtokV y (insertCoord i xMinus a) =
        ∑ z : Fin d → V, productRateMatrix d qtokV y z * ind (eraseCoord z i) := by
      rw [sum_equivCoordSplit i]
      simp only [ind, eraseCoord_insertCoord, mul_ite, mul_one, mul_zero]; rw [sum_comm]; simp
    have hrhs : looProductRateMatrix i qtokV (eraseCoord y i) xMinus =
        ∑ zMinus : {j : Fin d // j ≠ i} → V,
          looProductRateMatrix i qtokV (eraseCoord y i) zMinus * ind zMinus := by simp [ind]
    rw [hlhs, hrhs, sum_productRateMatrix_mul, sum_looProductRateMatrix_mul]
    rw [← add_sum_erase univ
      (fun k : Fin d ↦ ∑ b : V,
        qtokV (y k) b * (ind (eraseCoord (updateCoord y k b) i) - ind (eraseCoord y i)))
      (mem_univ i)]
    simp only [eraseCoord_updateCoord_same, sub_self, mul_zero, sum_const_zero, zero_add]
    rw [Finset.sum_subtype (univ.erase i) (p := fun k : Fin d ↦ k ≠ i)
      (fun _ ↦ by simp [mem_erase])
      (fun k : Fin d ↦ ∑ b : V,
        qtokV (y k) b * (ind (eraseCoord (updateCoord y k b) i) - ind (eraseCoord y i)))]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [eraseCoord_updateCoord_other]; rfl
  rw [sum_comm]; simp_rw [← mul_sum, hchar]; rw [sum_equivCoordSplit i]
  refine sum_congr rfl fun yMinus _ ↦ ?_
  simp only [eraseCoord_insertCoord, ← sum_mul, ← looMarginal_def]

/-- If $p$ evolves under the $d$-coordinate product rate matrix `productRateMatrix d qtokT`, then
for every coordinate $i$, the single-coordinate marginal `coordMarginal (p t') i` evolves under
the 1D rate matrix `coordRateMatrix qtokT`. -/
theorem hasDerivAt_coordMarginal_product [Fintype V] [DecidableEq V]
    (qtokT : Matrix V V ℝ) {p : ℝ → (Fin d → V) → ℝ} {t : ℝ} (i : Fin d)
    (hkolm : ∀ x : Fin d → V,
      HasDerivAt (fun t' ↦ p t' x)
        (∑ y : Fin d → V, p t y * productRateMatrix d qtokT y x) t) (a : V) :
    HasDerivAt (fun t' ↦ coordMarginal (p t') i a)
      (∑ c : V, coordMarginal (p t) i c * coordRateMatrix qtokT c a) t := by
  have hhd : HasDerivAt (fun t' ↦ coordMarginal (p t') i a)
      (∑ xMinus : {j : Fin d // j ≠ i} → V,
        ∑ y : Fin d → V, p t y * productRateMatrix d qtokT y (insertCoord i xMinus a)) t :=
    HasDerivAt.fun_sum (fun xMinus (_ : xMinus ∈ univ) ↦ hkolm (insertCoord i xMinus a))
  convert hhd using 1
  have hchar : ∀ y : Fin d → V,
      ∑ xMinus : {j : Fin d // j ≠ i} → V,
        productRateMatrix d qtokT y (insertCoord i xMinus a) =
        coordRateMatrix qtokT (y i) a := by
    intro y
    let ind : V → ℝ := fun c ↦ if c = a then 1 else 0
    have hlhs : ∑ xMinus : {j : Fin d // j ≠ i} → V,
        productRateMatrix d qtokT y (insertCoord i xMinus a) =
        ∑ z : Fin d → V, productRateMatrix d qtokT y z * ind (z i) := by
      rw [sum_equivCoordSplit i, sum_comm]; simp [ind]
    have hrhs : coordRateMatrix qtokT (y i) a =
        ∑ c : V, coordRateMatrix qtokT (y i) c * ind c := by simp [ind]
    rw [hlhs, hrhs, sum_productRateMatrix_mul, sum_coordRateMatrix_mul, sum_eq_single i]
    · simp
    · intro j _ hji; simp [updateCoord_other y _ hji.symm]
    · simp
  rw [sum_comm]; simp_rw [← mul_sum, hchar]; rw [sum_equivCoordSplit i, sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]

/-- **Proposition 5(iv), first identity (`\label{prop:it-results}`, `appendix/technical.tex`
line 23, proved in `appendix/proofs_tech.tex` lines 14–40)**:
when $v' \mapsto p_{v'}$ evolves under the $d$-coordinate product rate matrix
`productRateMatrix d qtokV`,
$\frac{\mathrm{d}}{\mathrm{d}v} \mathrm{DTC}(X_v) =
\sum_{i \in [d]} \left.\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})\right|_{t=v}$.
-/
theorem hasDerivAt_dualTotalCorrelation [Fintype V] [DecidableEq V]
    (qtokV : Matrix V V ℝ) {p : ℝ → (Fin d → V) → ℝ} {v : ℝ} (hp : ∀ x : Fin d → V, 0 < p v x)
    (hkolm : ∀ x : Fin d → V,
      HasDerivAt (fun v' ↦ p v' x)
        (∑ y : Fin d → V, p v y * productRateMatrix d qtokV y x) v) :
    HasDerivAt (fun v' ↦ dualTotalCorrelation (p v'))
      (∑ i : Fin d, miPartialDerivV qtokV (looMarginal (p v) i) (looCondProb (p v) i)) v := by
  have hent := hasDerivAt_shannonEntropy_product qtokV hp hkolm
  have hpos_loo_erase : ∀ (k : Fin d) (x : Fin d → V),
      0 < looMarginal (p v) k (eraseCoord x k) :=
    fun k x ↦ lt_of_lt_of_le (hp x) (le_looMarginal (fun z ↦ (hp z).le) x k)
  have hcond_ent : ∀ i ∈ (univ : Finset (Fin d)),
      HasDerivAt (fun v' ↦ condCoordEntropy (p v') i)
        ((∑ x : Fin d → V, p v x *
          ∑ b : V, qtokV (x i) b *
            Real.log (looCondProb (p v) i (eraseCoord x i) (x i) /
              looCondProb (p v) i (eraseCoord x i) b)) -
          miPartialDerivV qtokV (looMarginal (p v) i) (looCondProb (p v) i)) v := by
    intro i _
    rcases isEmpty_or_nonempty V with hV | ⟨⟨a0⟩⟩
    · have : IsEmpty (Fin d → V) := ⟨fun x ↦ isEmptyElim (x i)⟩
      have hfun : (fun v' ↦ condCoordEntropy (p v') i) = fun _ ↦ 0 := by
        ext v'; simp [condCoordEntropy, shannonEntropy, looEntropy, looMarginal_def]
      rw [hfun]; simpa [miPartialDerivV] using hasDerivAt_const v (0 : ℝ)
    · have hpos_loo : ∀ xMinus : {j : Fin d // j ≠ i} → V, 0 < looMarginal (p v) i xMinus := by
        intro xMinus; simpa using hpos_loo_erase i (insertCoord i xMinus a0)
      have hsum0 : ∑ xMinus : {j : Fin d // j ≠ i} → V,
          ∑ yMinus : {j : Fin d // j ≠ i} → V,
            looMarginal (p v) i yMinus * looProductRateMatrix i qtokV yMinus xMinus = 0 := by
        rw [sum_comm]; simp_rw [← mul_sum, sum_looProductRateMatrix_row, mul_zero, sum_const_zero]
      have h_ins : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (a : V) (j : {j : Fin d // j ≠ i}),
          insertCoord i xMinus a j.1 = xMinus j := fun xMinus a j ↦ insertCoord_other i xMinus a j.2
      have hloo_d : HasDerivAt (fun v' ↦ looEntropy (p v') i)
          (∑ x : Fin d → V, p v x *
            ∑ j : {j : Fin d // j ≠ i}, ∑ b : V, qtokV (x j.1) b *
              Real.log (looMarginal (p v) i (eraseCoord x i) /
                looMarginal (p v) i (updateEraseCoord (eraseCoord x i) j b))) v := by
        have hhd : HasDerivAt (fun v' ↦ looEntropy (p v') i)
            (-∑ xMinus : {j : Fin d // j ≠ i} → V,
              (∑ yMinus, looMarginal (p v) i yMinus * looProductRateMatrix i qtokV yMinus xMinus) *
                Real.log (looMarginal (p v) i xMinus)) v :=
          hasDerivAt_neg_sum_mul_log hpos_loo
            (hasDerivAt_looMarginal_product qtokV i hkolm) hsum0
        convert hhd using 1
        rw [sum_sum_mul_matrix_mul (looMarginal (p v) i) (looProductRateMatrix i qtokV)]
        simp_rw [sum_looProductRateMatrix_mul]
        rw [sum_equivCoordSplit i, ← sum_neg_distrib]
        refine sum_congr rfl fun xMinus _ ↦ ?_
        simp only [eraseCoord_insertCoord, h_ins, ← sum_mul, ← looMarginal_def, ← mul_neg]
        congr 1; rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [Real.log_div (hpos_loo xMinus).ne' (hpos_loo (updateEraseCoord xMinus j b)).ne']
        ring
      have hsub : HasDerivAt (fun v' ↦ condCoordEntropy (p v') i) _ v := hent.sub hloo_d
      convert hsub using 1
      have hsplit : (∑ k : Fin d, ∑ x : Fin d → V, p v x *
            ∑ b : V, qtokV (x k) b *
              Real.log (looCondProb (p v) k (eraseCoord x k) (x k) /
                looCondProb (p v) k (eraseCoord x k) b)) =
          (∑ x : Fin d → V, p v x *
            ∑ b : V, qtokV (x i) b *
              Real.log (looCondProb (p v) i (eraseCoord x i) (x i) /
                looCondProb (p v) i (eraseCoord x i) b)) +
          ∑ x : Fin d → V, p v x *
            ∑ j : {j : Fin d // j ≠ i}, ∑ b : V, qtokV (x j.1) b *
              Real.log (p v x / p v (updateCoord x j.1 b)) := by
        have hratio : ∀ (k : Fin d) (x : Fin d → V) (b : V),
            looCondProb (p v) k (eraseCoord x k) (x k) /
              looCondProb (p v) k (eraseCoord x k) b =
              p v x / p v (updateCoord x k b) := fun k x b ↦ by
          rw [looCondProb_def, looCondProb_def, insertCoord_eraseCoord_self, insertCoord_eraseCoord,
            div_div_div_cancel_right₀ (hpos_loo_erase k x).ne']
        rw [← add_sum_erase univ _ (mem_univ i)]; congr 1; simp_rw [hratio]
        rw [Finset.sum_subtype (univ.erase i) (p := fun k : Fin d ↦ k ≠ i)
          (fun _ ↦ by simp [mem_erase])
          (fun k : Fin d ↦ ∑ x : Fin d → V, p v x *
            ∑ b : V, qtokV (x k) b * Real.log (p v x / p v (updateCoord x k b))), sum_comm]
        exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
      rw [hsplit, add_sub_assoc, sub_eq_add_neg]; congr 1
      rw [← sum_sub_distrib, sum_equivCoordSplit i, miPartialDerivV, ← sum_neg_distrib]
      refine sum_congr rfl fun xMinus _ ↦ ?_
      rw [sum_comm (s := univ) (t := univ), mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [eraseCoord_insertCoord, h_ins, ← mul_sub, ← sum_sub_distrib]
      simp_rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
      have hupd : updateCoord (insertCoord i xMinus a) j.1 b =
          insertCoord i (updateEraseCoord xMinus j b) a := by
        rw [← insertCoord_eraseCoord_self (updateCoord (insertCoord i xMinus a) j.1 b) i,
          eraseCoord_updateCoord_other, eraseCoord_insertCoord,
          updateCoord_other _ _ j.2.symm, insertCoord_same]
      have hM1 := (hpos_loo xMinus).ne'
      have hM2 := (hpos_loo (updateEraseCoord xMinus j b)).ne'
      have hP1 := (hp (insertCoord i xMinus a)).ne'
      have hP2 := (hp (insertCoord i (updateEraseCoord xMinus j b) a)).ne'
      simp only [looCondProb_def, hupd]
      rw [Real.log_div hP1 hP2, Real.log_div hM1 hM2,
        Real.log_div (div_ne_zero hP2 hM2) (div_ne_zero hP1 hM1),
        Real.log_div hP2 hM2, Real.log_div hP1 hM1,
        mul_right_comm (qtokV (xMinus j) b), ← mul_assoc,
        mul_right_comm (looMarginal (p v) i xMinus), mul_div_cancel₀ _ hM1]
      ring
  have hsub : HasDerivAt (fun v' ↦ dualTotalCorrelation (p v')) _ v :=
    hent.sub (HasDerivAt.fun_sum hcond_ent)
  convert hsub using 1; rw [sum_sub_distrib]; ring

/-- **Proposition 5(iv), second identity (`\label{prop:it-results}`, `appendix/technical.tex`
line 24)**:
when $t' \mapsto p_{t'}$ evolves under the $d$-coordinate product rate matrix
`productRateMatrix d qtokT`,
$\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{TC}(X_t) =
\sum_{i \in [d]} \left.\frac{\partial}{\partial t} \mathrm{I}(X_t^i \,;\, X_v^{-i})\right|_{v=t}$.
-/
theorem hasDerivAt_totalCorrelation [Fintype V] [DecidableEq V]
    (qtokT : Matrix V V ℝ) {p : ℝ → (Fin d → V) → ℝ} {t : ℝ} (hp : ∀ x : Fin d → V, 0 < p t x)
    (hkolm : ∀ x : Fin d → V,
      HasDerivAt (fun t' ↦ p t' x)
        (∑ y : Fin d → V, p t y * productRateMatrix d qtokT y x) t) :
    HasDerivAt (fun t' ↦ totalCorrelation (p t'))
      (∑ i : Fin d, miPartialDerivT qtokT (looMarginal (p t) i) (looCondProb (p t) i)) t := by
  have hent := hasDerivAt_shannonEntropy_product qtokT hp hkolm
  have hcoord_ent : ∀ i ∈ (univ : Finset (Fin d)),
      HasDerivAt (fun t' ↦ coordEntropy (p t') i)
        (coordEntropyDeriv qtokT (coordMarginal (p t) i)) t := by
    intro i _
    have hpos_coord : ∀ a : V, 0 < coordMarginal (p t) i a := by
      intro a
      have : Nonempty V := ⟨a⟩
      obtain ⟨x0⟩ : Nonempty ({j : Fin d // j ≠ i} → V) := inferInstance
      exact lt_of_lt_of_le (hp (insertCoord i x0 a))
        (single_le_sum (fun xMinus _ ↦ (hp (insertCoord i xMinus a)).le) (mem_univ x0))
    exact hasDerivAt_shannonEntropy_coord qtokT hpos_coord
      (hasDerivAt_coordMarginal_product qtokT i hkolm)
  have hsub : HasDerivAt (fun t' ↦ totalCorrelation (p t')) _ t :=
    (HasDerivAt.fun_sum hcoord_ent).sub hent
  convert hsub using 1
  have hpos_loo : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < looMarginal (p t) i xMinus := fun i xMinus a ↦ by
    have h := lt_of_lt_of_le (hp (insertCoord i xMinus a))
      (le_looMarginal (fun z ↦ (hp z).le) (insertCoord i xMinus a) i)
    rwa [eraseCoord_insertCoord] at h
  have hmarg_eq : ∀ i : Fin d,
      twoTimeCoordMarginal (looMarginal (p t) i) (looCondProb (p t) i) =
        coordMarginal (p t) i := by
    intro i; ext a; rw [twoTimeCoordMarginal, coordMarginal]
    refine sum_congr rfl fun xMinus _ ↦ ?_
    rw [looCondProb_def, mul_div_cancel₀ _ (hpos_loo i xMinus a).ne']
  simp_rw [miPartialDerivT_def, hmarg_eq, sum_add_distrib]
  rw [sub_eq_add_neg]; congr 1; rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_equivCoordSplit i, ← sum_neg_distrib]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [eraseCoord_insertCoord, insertCoord_same]
  have hm := (hpos_loo i xMinus a).ne'
  have hC : ∀ c : V, looCondProb (p t) i xMinus c ≠ 0 :=
    fun c ↦ (div_pos (hp (insertCoord i xMinus c)) (hpos_loo i xMinus a)).ne'
  rw [← mul_assoc, looCondProb_def, mul_div_cancel₀ _ hm, ← mul_neg, ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun b _ ↦ ?_
  rw [← looCondProb_def, Real.log_div (hC b) (hC a), Real.log_div (hC a) (hC b)]; ring

/-- The mixed second partial derivative functional
$\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$
(Proposition 5(v), `appendix/technical.tex`, lines 27–33). -/
def miMixedPartialDeriv [Fintype V] {i : Fin d} (qtokT qtokV : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
    ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V, ∑ c : V,
      qtokV (xMinus j) b * qtokT a c * pCond (updateEraseCoord xMinus j b) a *
        (let rA := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
         let rC := pCond xMinus c / pCond (updateEraseCoord xMinus j b) c
         rA * Real.log (rA / rC) + rC - rA)

/-- Definitional unfolding of `miMixedPartialDeriv`. -/
lemma miMixedPartialDeriv_def [Fintype V] {i : Fin d} (qtokT qtokV : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ) (pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ) :
    miMixedPartialDeriv qtokT qtokV pV pCond =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V, ∑ c : V,
          qtokV (xMinus j) b * qtokT a c * pCond (updateEraseCoord xMinus j b) a *
            (let rA := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
             let rC := pCond xMinus c / pCond (updateEraseCoord xMinus j b) c
             rA * Real.log (rA / rC) + rC - rA) := rfl

/-- **Nonnegativity of $\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$**
(`\label{eq:second-par-der}`, `appendix/proofs_tech.tex`, line 71):
every term in `miMixedPartialDeriv` is a nonnegative multiple of `klTerm r(a) r(c)`. -/
theorem miMixedPartialDeriv_nonneg [Fintype V] {i : Fin d} {qtokT qtokV : Matrix V V ℝ}
    (hqT : ∀ a c : V, a ≠ c → 0 ≤ qtokT a c) (hqV : ∀ a b : V, a ≠ b → 0 ≤ qtokV a b)
    {pV : ({j : Fin d // j ≠ i} → V) → ℝ} (hpV : ∀ xMinus, 0 ≤ pV xMinus)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ} (hpCond : ∀ xMinus a, 0 < pCond xMinus a) :
    0 ≤ miMixedPartialDeriv qtokT qtokV pV pCond := by
  rw [miMixedPartialDeriv]
  refine sum_nonneg fun xMinus _ ↦ mul_nonneg (hpV xMinus) ?_
  refine sum_nonneg fun j _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ ?_
  by_cases hjb : xMinus j = b
  · rw [← hjb, updateEraseCoord_self]
    simp [div_self (hpCond xMinus a).ne', div_self (hpCond xMinus c).ne']
  · by_cases hac : a = c
    · subst hac; simp
    · have hrA : 0 < pCond xMinus a / pCond (updateEraseCoord xMinus j b) a :=
        div_pos (hpCond xMinus a) (hpCond (updateEraseCoord xMinus j b) a)
      have hrC : 0 < pCond xMinus c / pCond (updateEraseCoord xMinus j b) c :=
        div_pos (hpCond xMinus c) (hpCond (updateEraseCoord xMinus j b) c)
      have hkl : (pCond xMinus a / pCond (updateEraseCoord xMinus j b) a) *
          Real.log ((pCond xMinus a / pCond (updateEraseCoord xMinus j b) a) /
            (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) +
          (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c) -
          (pCond xMinus a / pCond (updateEraseCoord xMinus j b) a) =
          klTerm (pCond xMinus a / pCond (updateEraseCoord xMinus j b) a)
            (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c) := by
        rw [klTerm_eq_of_ne_zero _ hrC.ne']; ring
      dsimp only; rw [hkl]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hqV (xMinus j) b hjb) (hqT a c hac))
          (hpCond (updateEraseCoord xMinus j b) a).le)
        (klTerm_nonneg hrA.le hrC)

/-- Helper for Proposition 5(v): differentiating
$\sum_{a \in V} p(t', a) \log \frac{q(t', a)}{p(t', a)}$ along two solutions $p, q$ of the 1D
Kolmogorov forward equation of `coordRateMatrix qtokT`
(`appendix/proofs_tech.tex`, lines 44–68). -/
private lemma hasDerivAt_sum_mul_log_div_of_kolmogorov [Fintype V] [DecidableEq V]
    (qtokT : Matrix V V ℝ) {p q : ℝ → V → ℝ} {t : ℝ}
    (hp : ∀ a : V, 0 < p t a) (hq : ∀ a : V, 0 < q t a)
    (hp_kolm : ∀ a : V,
      HasDerivAt (fun t' ↦ p t' a) (∑ c : V, p t c * coordRateMatrix qtokT c a) t)
    (hq_kolm : ∀ a : V,
      HasDerivAt (fun t' ↦ q t' a) (∑ c : V, q t c * coordRateMatrix qtokT c a) t) :
    HasDerivAt (fun t' ↦ ∑ a : V, p t' a * Real.log (q t' a / p t' a))
      (∑ a : V, ∑ c : V, qtokT a c * q t a *
        (let rA := p t a / q t a
         let rC := p t c / q t c
         rA * Real.log (rA / rC) + rC - rA)) t := by
  have hcell : ∀ a ∈ (univ : Finset V),
      HasDerivAt (fun t' ↦ p t' a * Real.log (q t' a / p t' a))
        ((∑ c : V, p t c * coordRateMatrix qtokT c a) * Real.log (q t a / p t a) +
          (∑ c : V, q t c * coordRateMatrix qtokT c a) * (p t a / q t a) -
          (∑ c : V, p t c * coordRateMatrix qtokT c a)) t := by
    intro a _
    have hp0 := (hp a).ne'
    have hq0 := (hq a).ne'
    have hdiv : HasDerivAt (fun t' ↦ q t' a / p t' a)
        (((∑ c : V, q t c * coordRateMatrix qtokT c a) * p t a -
          q t a * (∑ c : V, p t c * coordRateMatrix qtokT c a)) / (p t a) ^ 2) t :=
      (hq_kolm a).div (hp_kolm a) hp0
    have hlogQP := hdiv.log (div_ne_zero hq0 hp0)
    have hmul : HasDerivAt (fun t' ↦ p t' a * Real.log (q t' a / p t' a)) _ t :=
      (hp_kolm a).mul hlogQP
    convert hmul using 1
    field_simp [hp0, hq0]; ring
  convert HasDerivAt.fun_sum hcell using 1
  have hsum0 : ∑ a : V, ∑ c : V, p t c * coordRateMatrix qtokT c a = 0 := by
    rw [sum_comm]; simp_rw [← mul_sum, sum_coordRateMatrix_row, mul_zero, sum_const_zero]
  simp only [sum_add_distrib, sum_sub_distrib, hsum0, sub_zero]
  rw [sum_sum_mul_matrix_mul (p t) (coordRateMatrix qtokT),
    sum_sum_mul_matrix_mul (q t) (coordRateMatrix qtokT)]
  simp_rw [sum_coordRateMatrix_mul, mul_sum]; rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  have hpA := (hp a).ne'; have hpC := (hp c).ne'
  have hqA := (hq a).ne'; have hqC := (hq c).ne'
  rw [Real.log_div (div_ne_zero hpA hqA) (div_ne_zero hpC hqC),
    Real.log_div hpA hqA, Real.log_div hpC hqC,
    Real.log_div hqC hpC, Real.log_div hqA hpA]
  field_simp [hpA, hpC, hqA, hqC]; ring

/-- **Proposition 5(v), `HasDerivAt` theorem (`\label{prop:it-results}`,
`appendix/technical.tex` lines 27–33, proved in `appendix/proofs_tech.tex` lines 41–73)**:
differentiating `miPartialDerivV` with respect to $t$ along the 1D Kolmogorov forward equation of
`coordRateMatrix qtokT` yields `miMixedPartialDeriv`. -/
theorem hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv [Fintype V] [DecidableEq V] {i : Fin d}
    (qtokT qtokV : Matrix V V ℝ) (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    {pCond : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ} {t : ℝ}
    (hpCond : ∀ xMinus a, 0 < pCond t xMinus a)
    (hkolm : ∀ xMinus a,
      HasDerivAt (fun t' ↦ pCond t' xMinus a)
        (∑ c : V, pCond t xMinus c * coordRateMatrix qtokT c a) t) :
    HasDerivAt (fun t' ↦ miPartialDerivV qtokV pV (pCond t'))
      (miMixedPartialDeriv qtokT qtokV pV (pCond t)) t := by
  have hfun : (fun t' ↦ miPartialDerivV qtokV pV (pCond t')) =
      fun t' ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ b : V, qtokV (xMinus j) b *
          ∑ a : V, pCond t' xMinus a *
            Real.log (pCond t' (updateEraseCoord xMinus j b) a / pCond t' xMinus a) := by
    ext t'; rw [miPartialDerivV]
    refine sum_congr rfl fun xMinus _ ↦ ?_
    congr 1
    refine sum_congr rfl fun j _ ↦ sum_comm.trans (sum_congr rfl fun b _ ↦ ?_)
    simp_rw [mul_assoc, ← mul_sum]
  rw [hfun]
  have hrow : ∀ xMinus ∈ (univ : Finset ({j : Fin d // j ≠ i} → V)),
      HasDerivAt (fun t' ↦ pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ b : V, qtokV (xMinus j) b *
          ∑ a : V, pCond t' xMinus a *
            Real.log (pCond t' (updateEraseCoord xMinus j b) a / pCond t' xMinus a))
        (pV xMinus * ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V, ∑ c : V,
          qtokV (xMinus j) b * qtokT a c * pCond t (updateEraseCoord xMinus j b) a *
            (let rA := pCond t xMinus a / pCond t (updateEraseCoord xMinus j b) a
             let rC := pCond t xMinus c / pCond t (updateEraseCoord xMinus j b) c
             rA * Real.log (rA / rC) + rC - rA)) t := by
    intro xMinus _
    have hj : ∀ j ∈ (univ : Finset {j : Fin d // j ≠ i}),
        HasDerivAt (fun t' ↦ ∑ b : V, qtokV (xMinus j) b *
          ∑ a : V, pCond t' xMinus a *
            Real.log (pCond t' (updateEraseCoord xMinus j b) a / pCond t' xMinus a))
          (∑ a : V, ∑ b : V, ∑ c : V,
            qtokV (xMinus j) b * qtokT a c * pCond t (updateEraseCoord xMinus j b) a *
              (let rA := pCond t xMinus a / pCond t (updateEraseCoord xMinus j b) a
               let rC := pCond t xMinus c / pCond t (updateEraseCoord xMinus j b) c
               rA * Real.log (rA / rC) + rC - rA)) t := by
      intro j _
      have hb : ∀ b ∈ (univ : Finset V),
          HasDerivAt (fun t' ↦ qtokV (xMinus j) b *
            ∑ a : V, pCond t' xMinus a *
              Real.log (pCond t' (updateEraseCoord xMinus j b) a / pCond t' xMinus a))
            (qtokV (xMinus j) b * ∑ a : V, ∑ c : V,
              qtokT a c * pCond t (updateEraseCoord xMinus j b) a *
                (let rA := pCond t xMinus a / pCond t (updateEraseCoord xMinus j b) a
                 let rC := pCond t xMinus c / pCond t (updateEraseCoord xMinus j b) c
                 rA * Real.log (rA / rC) + rC - rA)) t := fun b _ ↦
        (hasDerivAt_sum_mul_log_div_of_kolmogorov qtokT (hpCond xMinus)
          (hpCond (updateEraseCoord xMinus j b)) (hkolm xMinus)
          (hkolm (updateEraseCoord xMinus j b))).const_mul (qtokV (xMinus j) b)
      convert HasDerivAt.fun_sum hb using 1
      rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
      simp_rw [mul_sum]; refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
    exact (HasDerivAt.fun_sum hj).const_mul (pV xMinus)
  exact HasDerivAt.fun_sum hrow

end TwoTimeMutualInfo

end Papers.arxiv_2608_23554
