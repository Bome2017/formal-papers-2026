module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "An Information
   Theoretic Treatment of Yager's Probability Distribution Negation", arXiv:2608.00594 (v1),
   https://arxiv.org/abs/2608.00594, DOI: https://doi.org/10.1007/s00500-026-11413-9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_00594.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Entropy Families and Non-Representability of Rényi Entropy

Formalization of the classical Schur-concave entropy families in Section 2 (`\label{sec:pre}`,
Example 1, lines 360–369) of Roberto Bruno and Ugo Vaccaro, *"An Information Theoretic Treatment
of Yager's Probability Distribution Negation"* (`arXiv:2608.00594v1`).

We formalize Gini, base-$2$ Shannon, Tsallis, and base-$2$ Rényi entropies on `ProbSimplex n`,
bridge them to `InformationTheory.pmfEntropyBase`, `InformationTheory.tsallisEntropy`, and
`InformationTheory.pmfRenyiEntropy`, prove that all four families are Schur-concave on
`ProbSimplex n`, verify the strict concavity of the Gini, Shannon, and Tsallis $\phi$-entropy
generators, prove that base-$2$ Rényi entropy of order $\alpha \in (0, \infty) \setminus \{1\}$
cannot be represented on `ProbSimplex n` ($n \ge 3$) as a concave $\phi$-entropy, and exhibit the
$n = 2, \alpha = 2$ counterexample showing that $n \ge 3$ is sharp.

## Main declarations

- Gini entropy: `giniEntropy`, `giniEntropy_def`, `giniEntropy_eq_phiEntropy`,
  `strictConcaveOn_sub_sq`, `isSchurConcaveOn_giniEntropy`.
- Base-$2$ Shannon entropy: `shannonEntropyBase2`, `shannonEntropyBase2_def`,
  `shannonEntropyBase2_eq_phiEntropy`, `shannonEntropyBase2_eq_div_log_two`,
  `shannonEntropyBase2_eq_pmfEntropyBase`, `strictConcaveOn_neg_mul_logb_two`,
  `isSchurConcaveOn_shannonEntropyBase2`.
- Tsallis entropy: `tsallisEntropyPaper`, `tsallisEntropyPaper_def`,
  `tsallisEntropyPaper_eq_tsallisEntropy`, `tsallisEntropyPaper_eq_phiEntropy`,
  `strictConcaveOn_tsallis_gen`, `isSchurConcaveOn_tsallisEntropyPaper`.
- Base-$2$ Rényi entropy & non-representability: `renyiEntropyPaper`, `renyiEntropyPaper_def`,
  `renyiEntropyPaper_eq_toReal_pmfRenyiEntropy_div`, `isSchurConcaveOn_renyiEntropyPaper`,
  `not_exists_concave_phiEntropy_eq_renyiEntropyPaper`,
  `exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two`.

## Source correspondence

In `arXiv.tex` (`\label{sec:pre}`, lines 360–369):
- Gini entropy ($H_G(\mathbf{p}) = 1 - \sum_{i=1}^n p_i^2$): `giniEntropy`,
  `giniEntropy_eq_phiEntropy`, `strictConcaveOn_sub_sq`, `isSchurConcaveOn_giniEntropy`.
- Shannon entropy ($H(\mathbf{p}) = -\sum_{i=1}^n p_i \log_2 p_i$): `shannonEntropyBase2`,
  `shannonEntropyBase2_eq_phiEntropy`, `shannonEntropyBase2_eq_pmfEntropyBase`,
  `strictConcaveOn_neg_mul_logb_two`, `isSchurConcaveOn_shannonEntropyBase2`.
- Tsallis entropy ($H_q(\mathbf{p}) = \frac{1}{q - 1}(1 - \sum_{i=1}^n p_i^q)$):
  `tsallisEntropyPaper`, `tsallisEntropyPaper_eq_tsallisEntropy`,
  `tsallisEntropyPaper_eq_phiEntropy`, `strictConcaveOn_tsallis_gen`,
  `isSchurConcaveOn_tsallisEntropyPaper`.
- Rényi entropy ($H_\alpha(\mathbf{p}) = \frac{1}{1 - \alpha}\log_2 \sum_{i=1}^n p_i^\alpha$) and
  non-representability as a $\phi$-entropy: `renyiEntropyPaper`,
  `renyiEntropyPaper_eq_toReal_pmfRenyiEntropy_div`, `isSchurConcaveOn_renyiEntropyPaper`,
  `not_exists_concave_phiEntropy_eq_renyiEntropyPaper`,
  `exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two`.

## Formalization Notes

- **Section 2, Example 1, item 4 (`arXiv:2608.00594v1`, line 367)**: States without a dimension
  guard that Rényi entropy of order $\alpha \in (0, \infty) \setminus \{1\}$ is not a
  $\phi$-entropy. At $n = 2$ and $\alpha = 2$, $\phi(x) = -\frac{1}{2}\log_2(x^2 + (1 - x)^2)$ is
  strictly concave on $[0, 1]$ and satisfies $H_2(\mathbf{p}) = \sum_{i=1}^2 \phi(p_i)$ on
  $\mathcal{P}_2$ (`exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two`), whereas for all
  $n \ge 3$ and $\alpha \in (0, \infty) \setminus \{1\}$ no concave $\phi$ on $[0, 1]$ represents
  $H_\alpha$ on $\mathcal{P}_n$ (`not_exists_concave_phiEntropy_eq_renyiEntropyPaper`). See
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Filter Topology

namespace Papers.arxiv_2608_00594

section ClassicalEntropies

/-- The Gini–Simpson entropy $H_G(\mathbf{p}) = 1 - \sum_{i=1}^n p_i^2$. -/
def giniEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ := 1 - ∑ i : Fin n, p i ^ 2
lemma giniEntropy_def {n : ℕ} (p : Fin n → ℝ) : giniEntropy p = 1 - ∑ i : Fin n, p i ^ 2 := rfl

/-- On `ProbSimplex n`, `giniEntropy` equals `phiEntropy (fun x ↦ x - x ^ 2)`. -/
theorem giniEntropy_eq_phiEntropy {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    giniEntropy p = phiEntropy (fun x ↦ x - x ^ 2) p := by
  rw [giniEntropy_def, phiEntropy_def, Finset.sum_sub_distrib, sum_eq_one_of_mem_probSimplex hp]

/-- The Gini generator $x \mapsto x - x^2$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_sub_sq :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x - x ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hid : (a * x + b * y - (a * x + b * y) ^ 2) - (a * (x - x ^ 2) + b * (y - y ^ 2)) =
      a * b * (x - y) ^ 2 := by
    calc (a * x + b * y - (a * x + b * y) ^ 2) - (a * (x - x ^ 2) + b * (y - y ^ 2))
        = (a * x ^ 2 + b * y ^ 2) * (a + b) - (a * x + b * y) ^ 2 := by rw [hab]; ring
      _ = a * b * (x - y) ^ 2 := by ring
  linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

/-- `giniEntropy` is Schur-concave on `ProbSimplex n`. -/
theorem isSchurConcaveOn_giniEntropy (n : ℕ) :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) (giniEntropy (n := n)) := by
  rw [TauCeti.isSchurConcaveOn_iff]; intro p hp q hq hpq
  rw [giniEntropy_eq_phiEntropy hp, giniEntropy_eq_phiEntropy hq]
  exact TauCeti.isSchurConcaveOn_iff.mp
    (isSchurConcaveOn_phiEntropy strictConcaveOn_sub_sq.concaveOn) hp hq hpq

/-- Base-$2$ discrete Shannon entropy $H(\mathbf{p}) = -\sum_{i=1}^n p_i \log_2 p_i$. -/
def shannonEntropyBase2 {n : ℕ} (p : Fin n → ℝ) : ℝ := -∑ i : Fin n, p i * Real.logb 2 (p i)
lemma shannonEntropyBase2_def {n : ℕ} (p : Fin n → ℝ) :
    shannonEntropyBase2 p = -∑ i : Fin n, p i * Real.logb 2 (p i) := rfl

/-- `shannonEntropyBase2` equals `phiEntropy (fun x ↦ -x * Real.logb 2 x)`. -/
theorem shannonEntropyBase2_eq_phiEntropy {n : ℕ} (p : Fin n → ℝ) :
    shannonEntropyBase2 p = phiEntropy (fun x ↦ -x * Real.logb 2 x) p := by
  rw [shannonEntropyBase2_def, phiEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `shannonEntropyBase2 p` equals `(∑ i, Real.negMulLog (p i)) / Real.log 2`. -/
theorem shannonEntropyBase2_eq_div_log_two {n : ℕ} (p : Fin n → ℝ) :
    shannonEntropyBase2 p = (∑ i : Fin n, Real.negMulLog (p i)) / Real.log 2 := by
  rw [shannonEntropyBase2_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, Real.negMulLog]; ring

/-- Bridge from `shannonEntropyBase2 p` to `InformationTheory.pmfEntropyBase 2`. -/
theorem shannonEntropyBase2_eq_pmfEntropyBase {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    shannonEntropyBase2 p = InformationTheory.pmfEntropyBase 2 (pmfOfProbSimplex hp) := by
  rw [shannonEntropyBase2_eq_div_log_two, InformationTheory.pmfEntropyBase_def]
  simp only [toReal_pmfOfProbSimplex_apply, Nat.cast_ofNat]

/-- The binary Shannon generator $x \mapsto -x \log_2 x$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_neg_mul_logb_two :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x * Real.logb 2 x) := by
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos (by norm_num))
  have hsc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog := ⟨convex_Icc 0 1,
    fun x hx y hy hxy a b ha hb hab ↦ Real.strictConcaveOn_negMulLog.2 hx.1 hy.1 hxy ha hb hab⟩
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmul := mul_lt_mul_of_pos_left (hsc.2 hx hy hxy ha hb hab) hlog2
  have heq : ∀ z : ℝ, -z * Real.logb 2 z = (Real.log 2)⁻¹ * Real.negMulLog z :=
    fun z ↦ by rw [Real.logb, Real.negMulLog]; ring
  simp only [smul_eq_mul, heq] at hmul ⊢; linarith

/-- `shannonEntropyBase2` is Schur-concave on `ProbSimplex n`. -/
theorem isSchurConcaveOn_shannonEntropyBase2 (n : ℕ) :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) (shannonEntropyBase2 (n := n)) := by
  rw [TauCeti.isSchurConcaveOn_iff]; intro p hp q hq hpq
  rw [shannonEntropyBase2_eq_phiEntropy p, shannonEntropyBase2_eq_phiEntropy q]
  exact TauCeti.isSchurConcaveOn_iff.mp
    (isSchurConcaveOn_phiEntropy strictConcaveOn_neg_mul_logb_two.concaveOn) hp hq hpq

/-- Tsallis entropy $H_q^T(\mathbf{p}) = \frac{1}{q - 1}\left(1 - \sum_{i=1}^n p_i^q\right)$. -/
def tsallisEntropyPaper {n : ℕ} (q : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / (q - 1)) * (1 - ∑ i : Fin n, p i ^ q)
lemma tsallisEntropyPaper_def {n : ℕ} (q : ℝ) (p : Fin n → ℝ) :
    tsallisEntropyPaper q p = (1 / (q - 1)) * (1 - ∑ i : Fin n, p i ^ q) := rfl

/-- Bridge from `tsallisEntropyPaper q p` to `InformationTheory.tsallisEntropy q p`
for $q \ne 1$. -/
theorem tsallisEntropyPaper_eq_tsallisEntropy {n : ℕ} {q : ℝ} (hq : q ≠ 1) (p : Fin n → ℝ) :
    tsallisEntropyPaper q p = InformationTheory.tsallisEntropy q p := by
  rw [tsallisEntropyPaper_def, InformationTheory.tsallisEntropy_of_ne_one hq p,
    one_div, div_eq_inv_mul]

/-- On `ProbSimplex n`, `tsallisEntropyPaper q` equals
`phiEntropy (fun x ↦ (x - x ^ q) / (q - 1))`. -/
theorem tsallisEntropyPaper_eq_phiEntropy {n : ℕ} (q : ℝ) {p : Fin n → ℝ}
    (hp : p ∈ ProbSimplex n) :
    tsallisEntropyPaper q p = phiEntropy (fun x ↦ (x - x ^ q) / (q - 1)) p := by
  rw [tsallisEntropyPaper_def, phiEntropy_def, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_eq_one_of_mem_probSimplex hp, one_div, div_eq_inv_mul]

/-- The Tsallis generator $x \mapsto (x - x^q)/(q - 1)$ is strictly concave on $[0, 1]$ for all
$q > 0$, $q \ne 1$. -/
theorem strictConcaveOn_tsallis_gen {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (x - x ^ q) / (q - 1)) := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hid : (a * x + b * y - (a * x + b * y) ^ q) / (q - 1) -
      (a * ((x - x ^ q) / (q - 1)) + b * ((y - y ^ q) / (q - 1))) =
      ((a * x + b * y) ^ q - (a * (x ^ q) + b * (y ^ q))) / (1 - q) := by
    have : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm; field_simp [hne, this]; ring
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hlt_pow := (Real.strictConcaveOn_rpow hq0 hlt).2 hx.1 hy.1 hxy ha hb hab
    simp only [smul_eq_mul] at hlt_pow ⊢
    linarith [div_pos (by linarith : 0 < (a * x + b * y) ^ q - (a * (x ^ q) + b * (y ^ q)))
      (sub_pos.mpr hlt)]
  · have hlt_pow := (strictConvexOn_rpow hgt).2 hx.1 hy.1 hxy ha hb hab
    simp only [smul_eq_mul] at hlt_pow ⊢
    have hneg : ((a * x + b * y) ^ q - (a * (x ^ q) + b * (y ^ q))) / (1 - q) =
        ((a * (x ^ q) + b * (y ^ q)) - (a * x + b * y) ^ q) / (q - 1) := by
      have : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm; field_simp [hne, this]; ring
    linarith [div_pos (by linarith : 0 < (a * (x ^ q) + b * (y ^ q)) - (a * x + b * y) ^ q)
      (sub_pos.mpr hgt)]

/-- For $q > 0$, $q \ne 1$, `tsallisEntropyPaper q` is Schur-concave on `ProbSimplex n`. -/
theorem isSchurConcaveOn_tsallisEntropyPaper {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) (tsallisEntropyPaper q) := by
  rw [TauCeti.isSchurConcaveOn_iff]; intro p hp q' hq' hpq
  rw [tsallisEntropyPaper_eq_phiEntropy q hp, tsallisEntropyPaper_eq_phiEntropy q hq']
  exact TauCeti.isSchurConcaveOn_iff.mp
    (isSchurConcaveOn_phiEntropy (strictConcaveOn_tsallis_gen hq0 hq1).concaveOn) hp hq' hpq

/-- Base-$2$ Rényi entropy
$H_\alpha^R(\mathbf{p}) = \frac{1}{1 - \alpha} \log_2 \sum_{i=1}^n p_i^\alpha$. -/
def renyiEntropyPaper {n : ℕ} (α : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / (1 - α)) * Real.logb 2 (∑ i : Fin n, p i ^ α)
lemma renyiEntropyPaper_def {n : ℕ} (α : ℝ) (p : Fin n → ℝ) :
    renyiEntropyPaper α p = (1 / (1 - α)) * Real.logb 2 (∑ i : Fin n, p i ^ α) := rfl

private lemma sum_rpow_pos_of_mem_probSimplex {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n)
    (α : ℝ) : 0 < ∑ i : Fin n, p i ^ α := by
  obtain ⟨i₀, hi₀⟩ := ProbabilityTheory.IsProbDist.exists_pos hp
  exact (Real.rpow_pos_of_pos hi₀ α).trans_le (Finset.single_le_sum
    (fun i _ ↦ Real.rpow_nonneg (nonneg_of_mem_probSimplex hp i) α) (Finset.mem_univ i₀))

/-- Bridge from `renyiEntropyPaper α p` to `InformationTheory.pmfRenyiEntropy` for $\alpha > 0$,
$\alpha \ne 1$. -/
theorem renyiEntropyPaper_eq_toReal_pmfRenyiEntropy_div {n : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    renyiEntropyPaper α p =
      (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) (pmfOfProbSimplex hp)).toReal /
        Real.log 2 := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦ hα₁ <| by
    have ht := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal hα₀.le, ENNReal.toReal_one] at ht
  rw [InformationTheory.pmfRenyiEntropy_fintype h0 h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hα₀.le]
  simp only [toReal_pmfOfProbSimplex_apply]
  have hsum_pos := sum_rpow_pos_of_mem_probSimplex hp α
  have hnn : 0 ≤ (1 - α)⁻¹ * Real.log (∑ i : Fin n, p i ^ α) := by
    have hexp : ∀ i : Fin n, (α < 1 → p i ≤ p i ^ α) ∧ (1 < α → p i ^ α ≤ p i) := fun i ↦ by
      rcases eq_or_lt_of_le (nonneg_of_mem_probSimplex hp i) with hpi0 | hpi_pos
      · simp [← hpi0, Real.zero_rpow hα₀.ne']
      · exact ⟨fun h ↦ by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpi_pos (le_one_of_mem_probSimplex hp i) h.le,
          fun h ↦ by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpi_pos (le_one_of_mem_probSimplex hp i) h.le⟩
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (Real.log_nonneg <|
        (sum_eq_one_of_mem_probSimplex hp).symm.trans_le
          (Finset.sum_le_sum fun i _ ↦ (hexp i).1 hlt))
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
        (Real.log_nonpos hsum_pos.le <| (Finset.sum_le_sum fun i _ ↦ (hexp i).2 hgt).trans_eq
          (sum_eq_one_of_mem_probSimplex hp))
  rw [ENNReal.toReal_ofReal hnn, renyiEntropyPaper_def, Real.logb, one_div]; ring

/-- For $\alpha > 0$, $\alpha \ne 1$, `renyiEntropyPaper α` is Schur-concave on `ProbSimplex n`. -/
theorem isSchurConcaveOn_renyiEntropyPaper {n : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) (renyiEntropyPaper α) := by
  rw [TauCeti.isSchurConcaveOn_iff]; intro p hp q hq hpq
  rw [renyiEntropyPaper_def, renyiEntropyPaper_def]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (sum_rpow_pos_of_mem_probSimplex hq α)
      (hpq.sum_comp_ge_of_concaveOn (f := fun x : ℝ ↦ x ^ α) ⟨convex_Icc 0 1,
        fun x hx y hy a b ha hb hab ↦ (Real.strictConcaveOn_rpow hα₀ hlt).concaveOn.2 hx.1 hy.1
          ha hb hab⟩ fun i ↦ mem_Icc_of_mem_probSimplex hq i))
      (div_nonneg zero_le_one (sub_nonneg.mpr hlt.le))
  · exact mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (sum_rpow_pos_of_mem_probSimplex hp α)
      (hpq.sum_comp_le_of_convexOn (f := fun x : ℝ ↦ x ^ α) ⟨convex_Icc 0 1,
        fun x hx y hy a b ha hb hab ↦ (strictConvexOn_rpow hgt).convexOn.2 hx.1 hy.1
          ha hb hab⟩ fun i ↦ mem_Icc_of_mem_probSimplex hq i))
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr hgt.le))

private def threeTuple (n : ℕ) (a b d : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then d else 0

private lemma sum_comp_threeTuple {n : ℕ} (hn : 3 ≤ n) (a b d : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (threeTuple n a b d i) = g a + g b + g d + ((n : ℝ) - 3) * g 0 := by
  classical
  have hsingle : ∀ (k : ℕ) (hk : k < n) (v : ℝ), ∑ i : Fin n, (if i.val = k then v else 0) = v :=
    fun k hk v ↦ (Finset.sum_eq_single (⟨k, hk⟩ : Fin n)
      (fun i _ hi ↦ by split_ifs with h; { exact absurd (Fin.ext h) hi }; { rfl })
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  have hsum : ∑ i : Fin n, (g (threeTuple n a b d i) - g 0) =
      (g a - g 0) + (g b - g 0) + (g d - g 0) := by
    simp_rw [show ∀ i : Fin n, g (threeTuple n a b d i) - g 0 = (if i.val = 0 then g a - g 0
        else 0) + (if i.val = 1 then g b - g 0 else 0) + (if i.val = 2 then g d - g 0 else 0)
      from fun i ↦ by dsimp only [threeTuple]; split_ifs <;> simp_all,
      Finset.sum_add_distrib, hsingle 0 (by omega), hsingle 1 (by omega), hsingle 2 (by omega)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith [show (n : ℝ) * g 0 = 3 * g 0 + ((n : ℝ) - 3) * g 0 by ring]

private lemma threeTuple_mem_probSimplex {n : ℕ} (hn : 3 ≤ n) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a + b + d = 1) :
    threeTuple n a b d ∈ ProbSimplex n := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
  ⟨fun i ↦ by dsimp only [threeTuple]; split_ifs <;> linarith, by
    have h := sum_comp_threeTuple hn a b d id; simp only [id_eq, mul_zero, add_zero] at h
    linarith⟩

private lemma concaveOn_secant_anti_four {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {a b u v : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hab : a < b) (huv : u < v) (hau : a ≤ u) (hbv : b ≤ v) :
    (f v - f u) / (v - u) ≤ (f b - f a) / (b - a) := by
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.trans hab.le, hbv.trans hv.2⟩
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.trans hau, huv.le.trans hv.2⟩
  rcases lt_trichotomy b u with hbu | rfl | hub
  · exact (hf.slope_anti_adjacent hb hv hbu huv).trans (hf.slope_anti_adjacent ha hu hab hbu)
  · exact hf.slope_anti_adjacent ha hv hab huv
  · have h2' : (f b - f u) / (b - u) ≤ (f b - f a) / (b - a) := by
      rcases eq_or_lt_of_le hau with rfl | hau'; · exact le_rfl
      · have h2 := hf.neg.secant_mono_aux3 ha hb hau' hub; simp only [Pi.neg_apply] at h2
        rw [div_le_div_iff₀ (sub_pos.mpr hub) (sub_pos.mpr hab)]
        rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hub)] at h2; linarith
    rcases eq_or_lt_of_le hbv with rfl | hbv'; · exact h2'
    · have h1 := hf.neg.secant_mono_aux2 hu hv hub hbv'; simp only [Pi.neg_apply] at h1
      have h1' : (f v - f u) / (v - u) ≤ (f b - f u) / (b - u) := by
        rw [div_le_div_iff₀ (sub_pos.mpr huv) (sub_pos.mpr hub)]
        rw [div_le_div_iff₀ (sub_pos.mpr hub) (sub_pos.mpr huv)] at h1; linarith
      exact h1'.trans h2'

private lemma tendsto_log_one_add_div :
    Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_inv_mul] using (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero

private lemma tendsto_sub_rpow_div {c α : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ ((c - t) ^ α - c ^ α) / t) (𝓝[>] 0) (𝓝 (-(α * c ^ (α - 1)))) := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * c ^ (α - 1)) (c - 0) := by
    convert Real.hasDerivAt_rpow_const (Or.inl hc.ne') using 1; simp
  have hd : HasDerivAt (fun t : ℝ ↦ (c - t) ^ α) (-(α * c ^ (α - 1))) 0 :=
    (hd1.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub c)).congr_deriv (by ring)
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right

private lemma rpow_one_sub_eq_div {t α : ℝ} (ht : 0 < t) : t ^ (1 - α) = t / t ^ α := by
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, Real.rpow_neg ht.le, div_eq_mul_inv]

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma tendsto_scaled_log_div_of_nonzero {u r : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hr_zero : Tendsto r (𝓝[>] 0) (𝓝 0)) (hr_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < r t)
    (hur : Tendsto (fun t ↦ u t / r t) (𝓝[>] 0) (𝓝 L)) (κ : ℝ) :
    Tendsto (fun t : ℝ ↦ (κ * Real.log (1 + u t)) / r t) (𝓝[>] 0) (𝓝 (κ * L)) := by
  have hr_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, r t ≠ 0 := hr_pos.mono fun _ h ↦ h.ne'
  have hu_zero : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hcongr : u =ᶠ[𝓝[>] 0] fun t ↦ (u t / r t) * r t :=
      hr_ne.mono fun t ht ↦ (div_mul_cancel₀ _ ht).symm
    simpa using (hur.mul hr_zero).congr' hcongr.symm
  have hu_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, u t ≠ 0 := by
    rcases lt_or_gt_of_ne hL with hL_neg | hL_pos
    · filter_upwards [hur.eventually (Iio_mem_nhds hL_neg), hr_pos] with t ht hrt
      exact ((div_neg_iff.mp ht).resolve_left fun h ↦ absurd hrt (not_lt.mpr h.2.le)).1.ne
    · filter_upwards [hur.eventually (Ioi_mem_nhds hL_pos), hr_pos] with t ht hrt
      exact ((div_pos_iff_of_pos_right hrt).mp ht).ne'
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + u t) / u t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_log_one_add_div.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero hu_ne)
  have hcongr : (fun t : ℝ ↦ (κ * Real.log (1 + u t)) / r t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ κ * (Real.log (1 + u t) / u t) * (u t / r t) := by
    filter_upwards [hu_ne, hr_ne] with t hut hrt; field_simp [hut, hrt]
  simpa [mul_one] using ((tendsto_const_nhds.mul hlog).mul hur).congr' hcongr.symm

/-- For $n \ge 3$ and $\alpha > 0$, $\alpha \ne 1$, base-$2$ Rényi entropy `renyiEntropyPaper α`
cannot be represented on `ProbSimplex n` as `phiEntropy φ` for any concave function $\phi$ on
$[0, 1]$. -/
theorem not_exists_concave_phiEntropy_eq_renyiEntropyPaper {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ¬ ∃ φ : ℝ → ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ ∧
      ∀ p ∈ ProbSimplex n, renyiEntropyPaper α p = phiEntropy φ p := by
  rintro ⟨φ, hφ, heq⟩; have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hident : ∀ (c t : ℝ), 0 < c → c < 1 → 0 < t → t < c →
      (φ t - φ 0) + (φ (c - t) - φ c) = (1 / ((1 - α) * Real.log 2)) *
        Real.log (1 + (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α)) := by
    intro c t hc0 hc1 ht0 htc
    have hp1 := threeTuple_mem_probSimplex hn ht0.le (sub_nonneg.mpr htc.le)
      (sub_nonneg.mpr hc1.le) (by ring)
    have hp2 := threeTuple_mem_probSimplex hn le_rfl hc0.le (sub_nonneg.mpr hc1.le) (by ring)
    have hphi_diff : phiEntropy φ (threeTuple n t (c - t) (1 - c)) -
        phiEntropy φ (threeTuple n 0 c (1 - c)) = (φ t - φ 0) + (φ (c - t) - φ c) := by
      rw [phiEntropy_def, phiEntropy_def, sum_comp_threeTuple hn t (c - t) (1 - c) φ,
        sum_comp_threeTuple hn 0 c (1 - c) φ]; ring
    have hsum1 : ∑ i : Fin n, (threeTuple n t (c - t) (1 - c) i) ^ α =
        t ^ α + (c - t) ^ α + (1 - c) ^ α := by
      rw [sum_comp_threeTuple hn t (c - t) (1 - c) (fun x ↦ x ^ α), Real.zero_rpow hα₀.ne']; ring
    have hsum2 : ∑ i : Fin n, (threeTuple n 0 c (1 - c) i) ^ α = c ^ α + (1 - c) ^ α := by
      rw [sum_comp_threeTuple hn 0 c (1 - c) (fun x ↦ x ^ α), Real.zero_rpow hα₀.ne']; ring
    have hD_pos : 0 < c ^ α + (1 - c) ^ α :=
      add_pos (Real.rpow_pos_of_pos hc0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hc1) α)
    have hN_pos : 0 < t ^ α + (c - t) ^ α + (1 - c) ^ α :=
      add_pos (add_pos (Real.rpow_pos_of_pos ht0 α) (Real.rpow_pos_of_pos (sub_pos.mpr htc) α))
        (Real.rpow_pos_of_pos (sub_pos.mpr hc1) α)
    have hrenyi_diff : renyiEntropyPaper α (threeTuple n t (c - t) (1 - c)) -
        renyiEntropyPaper α (threeTuple n 0 c (1 - c)) = (1 / ((1 - α) * Real.log 2)) *
          Real.log (1 + (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α)) := by
      rw [renyiEntropyPaper_def, renyiEntropyPaper_def, hsum1, hsum2, ← mul_sub,
        ← Real.logb_div hN_pos.ne' hD_pos.ne', show (t ^ α + (c - t) ^ α + (1 - c) ^ α) /
          (c ^ α + (1 - c) ^ α) = 1 + (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α) by
          field_simp [hD_pos.ne']; ring, Real.logb]
      have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm; field_simp [hne1, hlog2_pos.ne']
    linarith [heq _ hp1, heq _ hp2]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hlim_c : ∀ {c : ℝ}, 0 < c → c < 1 → Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t ^ α) (𝓝[>] 0)
        (𝓝 (((1 - α) * Real.log 2 * (c ^ α + (1 - c) ^ α))⁻¹)) := by
      intro c hc0 hc1; have hc2 : 0 < c / 2 := half_pos hc0
      have hD_pos : 0 < c ^ α + (1 - c) ^ α :=
        add_pos (Real.rpow_pos_of_pos hc0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hc1) α)
      let M : ℝ := max |(φ 1 - φ c) / (1 - c)| |(φ (c / 2) - φ 0) / (c / 2)|
      have hphi_bound : ∀ t ∈ Set.Ioo (0 : ℝ) (c / 2), |φ (c - t) - φ c| ≤ M * t := by
        intro t ht
        have hct_mem : c - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hlo : (φ 1 - φ c) / (1 - c) ≤ (φ c - φ (c - t)) / t := by
          simpa [sub_sub_cancel] using hφ.slope_anti_adjacent (x := c - t) (y := c) (z := 1)
            hct_mem ⟨zero_le_one, le_rfl⟩ (by linarith [ht.1]) hc1
        have hhi : (φ c - φ (c - t)) / t ≤ (φ (c / 2) - φ 0) / (c / 2) := by
          simpa [sub_zero, sub_sub_cancel] using
            (hφ.slope_anti_adjacent (x := c / 2) (y := c - t) (z := c) ⟨hc2.le, by linarith⟩
              ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.2])
              (by linarith [ht.1])).trans
            (hφ.slope_anti_adjacent (x := 0) (y := c / 2) (z := c - t) ⟨le_rfl, zero_le_one⟩
              hct_mem hc2 (by linarith [ht.2]))
        have habs_div : |(φ c - φ (c - t)) / t| ≤ M := abs_le.mpr
          ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
            hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
        rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1] at habs_div
        simpa [abs_sub_comm] using habs_div
      have ht_pow_zero := tendsto_rpow_nhdsGT_zero (sub_pos.mpr hlt)
      have hterm1 : Tendsto (fun t : ℝ ↦ (φ (c - t) - φ c) / t ^ α) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using ht_pow_zero.const_mul M)
        filter_upwards [Ioo_mem_nhdsGT hc2] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht.1 α)]
        exact (div_le_div_of_nonneg_right (hphi_bound t ht)
          (Real.rpow_pos_of_pos ht.1 α).le).trans_eq
          (by rw [mul_div_assoc, ← rpow_one_sub_eq_div ht.1])
      have hdelta_div :
          Tendsto (fun t : ℝ ↦ (t ^ α + (c - t) ^ α - c ^ α) / t ^ α) (𝓝[>] 0) (𝓝 1) := by
        have h2 := (tendsto_sub_rpow_div (α := α) hc0).mul ht_pow_zero; rw [mul_zero] at h2
        have hcongr : (fun t : ℝ ↦ (t ^ α + (c - t) ^ α - c ^ α) / t ^ α) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ 1 + (((c - t) ^ α - c ^ α) / t) * t ^ (1 - α) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have htp : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
          rw [rpow_one_sub_eq_div ht]; field_simp [ht.ne', htp]; ring
        simpa using (tendsto_const_nhds.add h2).congr' hcongr.symm
      let u : ℝ → ℝ := fun t ↦ (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α)
      have hu_div_pow :
          Tendsto (fun t : ℝ ↦ u t / t ^ α) (𝓝[>] 0) (𝓝 ((c ^ α + (1 - c) ^ α)⁻¹)) := by
        rw [show (fun t : ℝ ↦ u t / t ^ α) = fun t : ℝ ↦
          ((t ^ α + (c - t) ^ α - c ^ α) / t ^ α) * (c ^ α + (1 - c) ^ α)⁻¹ by
          ext t; dsimp only [u]; ring]
        simpa using hdelta_div.mul tendsto_const_nhds
      have hrhs_div := tendsto_scaled_log_div_of_nonzero (inv_ne_zero hD_pos.ne')
        (tendsto_rpow_nhdsGT_zero hα₀)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            exact Real.rpow_pos_of_pos ht α) hu_div_pow (1 / ((1 - α) * Real.log 2))
      rw [show (1 / ((1 - α) * Real.log 2)) * (c ^ α + (1 - c) ^ α)⁻¹ =
        ((1 - α) * Real.log 2 * (c ^ α + (1 - c) ^ α))⁻¹ by
        have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne1, hlog2_pos.ne', hD_pos.ne']] at hrhs_div
      have hlhs_congr : (fun t : ℝ ↦ (φ t - φ 0) / t ^ α) =ᶠ[𝓝[>] 0] fun t : ℝ ↦
          ((1 / ((1 - α) * Real.log 2)) * Real.log (1 + u t)) / t ^ α -
            (φ (c - t) - φ c) / t ^ α := by
        filter_upwards [Ioo_mem_nhdsGT hc0] with t ht
        have hid := hident c t hc0 hc1 ht.1 ht.2
        dsimp only [u]; rw [← hid, add_div, add_sub_cancel_right]
      simpa using (hrhs_div.sub hterm1).congr' hlhs_congr.symm
    have heq_lim := tendsto_nhds_unique (hlim_c (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
      (hlim_c (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num))
    have hD_eq : (1 / 2 : ℝ) ^ α + (1 - 1 / 2 : ℝ) ^ α = (1 / 4 : ℝ) ^ α + (1 - 1 / 4 : ℝ) ^ α :=
      mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hlt.ne') hlog2_pos.ne') (inv_inj.mp heq_lim)
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hstrict := (Real.strictConcaveOn_rpow hα₀ hlt).2
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 / 4 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4) h12 h12 (by norm_num)
    simp only [smul_eq_mul] at hstrict; norm_num at hD_eq hstrict; linarith
  · let g : ℝ → ℝ := fun c ↦ (α / ((α - 1) * Real.log 2)) * (c ^ (α - 1) / (c ^ α + (1 - c) ^ α))
    have hrhs_lim : ∀ {c : ℝ}, 0 < c → c < 1 →
        Tendsto (fun t : ℝ ↦ ((1 / ((1 - α) * Real.log 2)) *
          Real.log (1 + (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α))) / t)
          (𝓝[>] 0) (𝓝 (g c)) := by
      intro c hc0 hc1
      have hD_pos : 0 < c ^ α + (1 - c) ^ α :=
        add_pos (Real.rpow_pos_of_pos hc0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hc1) α)
      have hdelta_t : Tendsto (fun t : ℝ ↦ (t ^ α + (c - t) ^ α - c ^ α) / t)
          (𝓝[>] 0) (𝓝 (-(α * c ^ (α - 1)))) := by
        have hcongr : (fun t : ℝ ↦ (t ^ α + (c - t) ^ α - c ^ α) / t) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ t ^ (α - 1) + ((c - t) ^ α - c ^ α) / t := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [add_sub_assoc, add_div, show t ^ α / t = t ^ (α - 1) by
            rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_one,
              div_eq_mul_inv]]
        simpa using ((tendsto_rpow_nhdsGT_zero (sub_pos.mpr hgt)).add
          (tendsto_sub_rpow_div (α := α) hc0)).congr' hcongr.symm
      let u : ℝ → ℝ := fun t ↦ (t ^ α + (c - t) ^ α - c ^ α) / (c ^ α + (1 - c) ^ α)
      have hu_div_t : Tendsto (fun t : ℝ ↦ u t / t) (𝓝[>] 0)
          (𝓝 ((-(α * c ^ (α - 1))) / (c ^ α + (1 - c) ^ α))) := by
        rw [show (fun t : ℝ ↦ u t / t) = fun t : ℝ ↦
          ((t ^ α + (c - t) ^ α - c ^ α) / t) / (c ^ α + (1 - c) ^ α) by
          ext t; dsimp only [u]; ring]
        exact hdelta_t.div_const _
      have hL_ne : (-(α * c ^ (α - 1))) / (c ^ α + (1 - c) ^ α) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_pos hα₀ (Real.rpow_pos_of_pos hc0 _)).ne') hD_pos.ne'
      have hres := tendsto_scaled_log_div_of_nonzero hL_ne
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin hu_div_t
        (1 / ((1 - α) * Real.log 2))
      have hlim_eq :
          (1 / ((1 - α) * Real.log 2)) * ((-(α * c ^ (α - 1))) / (c ^ α + (1 - c) ^ α)) = g c := by
        dsimp only [g]; have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hgt.ne
        have hne2 : α - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne1, hne2, hlog2_pos.ne', hD_pos.ne']; ring
      rwa [hlim_eq] at hres
    have hg_le : ∀ {c : ℝ}, 3 / 4 < c → c < 1 → g (3 / 4) ≤ g c := by
      intro c hc34 hc1
      refine le_of_tendsto_of_tendsto (hrhs_lim (by norm_num) (by norm_num))
        (hrhs_lim (by linarith) hc1) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      have hid34 := hident (3 / 4) t (by norm_num) (by norm_num) ht.1 (by linarith [ht.2])
      have hidc := hident c t (by linarith) hc1 ht.1 (by linarith [ht.2])
      have hsec := concaveOn_secant_anti_four hφ ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith, hc1.le⟩ (by linarith [ht.1] : 3 / 4 - t < 3 / 4)
        (by linarith [ht.1] : c - t < c) (by linarith) hc34.le
      rw [show 3 / 4 - (3 / 4 - t) = t by ring, show c - (c - t) = t by ring] at hsec
      have hlhs_le : ((φ t - φ 0) + (φ (3 / 4 - t) - φ (3 / 4))) / t ≤
          ((φ t - φ 0) + (φ (c - t) - φ c)) / t := by
        rw [div_le_div_iff_of_pos_right ht.1]; linarith [(div_le_div_iff_of_pos_right ht.1).mp hsec]
      rwa [← hid34, ← hidc]
    have hg_tendsto : Tendsto g (𝓝[<] 1) (𝓝 (α / ((α - 1) * Real.log 2))) := by
      have hc1 : ContinuousAt (fun c : ℝ ↦ c ^ (α - 1)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hc2 : ContinuousAt (fun c : ℝ ↦ c ^ α) 1 :=
        (Real.continuous_rpow_const hα₀.le).continuousAt
      have hc3 : ContinuousAt (fun c : ℝ ↦ (1 - c) ^ α) 1 :=
        ((Real.continuous_rpow_const hα₀.le).comp (continuous_const.sub continuous_id)).continuousAt
      have hden : (1 : ℝ) ^ α + (1 - 1 : ℝ) ^ α ≠ 0 := by simp [Real.zero_rpow hα₀.ne']
      rw [← (by dsimp only [g]; simp [Real.zero_rpow hα₀.ne'] : g 1 = α / ((α - 1) * Real.log 2))]
      exact (continuousAt_const.mul (hc1.div (hc2.add hc3) hden)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hg_le_lim : g (3 / 4) ≤ α / ((α - 1) * Real.log 2) := by
      have : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot 1; refine ge_of_tendsto hg_tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with c hc
      exact hg_le hc.1 hc.2
    have hcoeff_pos : 0 < α / ((α - 1) * Real.log 2) :=
      div_pos hα₀ (mul_pos (sub_pos.mpr hgt) hlog2_pos)
    have hratio_gt1 : 1 < (3 / 4 : ℝ) ^ (α - 1) / ((3 / 4 : ℝ) ^ α + (1 - 3 / 4 : ℝ) ^ α) := by
      have hden_pos : 0 < (3 / 4 : ℝ) ^ α + (1 - 3 / 4 : ℝ) ^ α := by positivity
      rw [one_lt_div hden_pos, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
      have hsplit : ∀ x : ℝ, 0 < x → x ^ α = x * x ^ (α - 1) := fun x hx ↦ by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx, Real.rpow_one]
      rw [hsplit (3 / 4) (by norm_num), hsplit (1 / 4) (by norm_num)]
      linarith [Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 3 / 4) (sub_pos.mpr hgt)]
    exact (by dsimp only [g]; simpa using mul_lt_mul_of_pos_left hratio_gt1 hcoeff_pos :
      α / ((α - 1) * Real.log 2) < g (3 / 4)).not_ge hg_le_lim

/-- **Sharpness at $n = 2$ (counterexample to non-representability on `ProbSimplex 2`)**:
at $n = 2$ and $\alpha = 2$, the smooth generator
$\phi(x) = -\frac{1}{2}\log_2(x^2 + (1 - x)^2)$ is strictly concave on $[0, 1]$ and satisfies
`renyiEntropyPaper 2 p = phiEntropy φ p` for every $\mathbf{p} \in \mathcal{P}_2$. -/
theorem exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two :
    ∃ φ : ℝ → ℝ, StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ ∧
      ∀ p ∈ ProbSimplex 2, renyiEntropyPaper 2 p = phiEntropy φ p := by
  let u : ℝ → ℝ := fun x ↦ x ^ 2 + (1 - x) ^ 2
  let φ : ℝ → ℝ := fun x ↦ -(1 / 2) * Real.logb 2 (u x)
  have hu_pos : ∀ x : ℝ, 0 < u x := fun x ↦ by
    dsimp only [u]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (4 * x - 2) x := fun x ↦ by
    have hu_eq : u = fun t : ℝ ↦ 2 * t ^ 2 - 2 * t + 1 := by ext t; dsimp only [u]; ring
    rw [hu_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.fun_sub h2).add_const (1 : ℝ) using 1; ring
  have hφ_eq : φ = fun x ↦ -(1 / (2 * Real.log 2)) * Real.log (u x) := by
    ext x; simp only [φ, Real.logb]; ring
  have hφ_deriv : ∀ x : ℝ,
      HasDerivAt φ (-(1 / (2 * Real.log 2)) * ((4 * x - 2) / u x)) x := fun x ↦ by
    rw [hφ_eq]; exact ((hu_deriv x).log (hu_pos x).ne').const_mul (-(1 / (2 * Real.log 2)))
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hφ_deriv x).continuousAt
  have hderiv_eq : deriv φ = fun x ↦ -(1 / (2 * Real.log 2)) * ((4 * x - 2) / u x) :=
    funext fun x ↦ (hφ_deriv x).deriv
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt (deriv φ) (-(1 / (2 * Real.log 2)) * ((8 * x * (1 - x)) / (u x) ^ 2)) x :=
    fun x ↦ by
      rw [hderiv_eq]
      have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t - 2) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).sub_const 2
      have hquot : HasDerivAt (fun t : ℝ ↦ (4 * t - 2) / u t)
          ((8 * x * (1 - x)) / (u x) ^ 2) x := by
        convert hnum.fun_div (hu_deriv x) (hu_pos x).ne' using 1
        dsimp only [u]; ring
      exact hquot.const_mul (-(1 / (2 * Real.log 2)))
  refine ⟨φ, StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc (0 : ℝ) 1) hφ_cont.continuousOn ?_,
    fun p hp ↦ ?_⟩
  · rw [interior_Icc]
    refine strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hg_deriv x).deriv]
    have hpos1 : 0 < (8 * x * (1 - x)) / (u x) ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2))
        (sq_pos_of_pos (hu_pos x))
    have hneg1 : -(1 / (2 * Real.log 2)) < 0 :=
      neg_lt_zero.mpr (one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
    exact mul_neg_of_neg_of_pos hneg1 hpos1
  · obtain ⟨_, hp_sum⟩ := mem_probSimplex_iff_nonneg_sum_eq_one.mp hp
    rw [Fin.sum_univ_two] at hp_sum
    rw [renyiEntropyPaper_def, phiEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.rpow_two (p 0), Real.rpow_two (p 1)]
    dsimp only [φ, u]
    rw [show 1 - p 0 = p 1 by linarith, show 1 - p 1 = p 0 by linarith,
      show p 1 ^ 2 + p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 by ring]
    ring

end ClassicalEntropies

end Papers.arxiv_2608_00594
end
