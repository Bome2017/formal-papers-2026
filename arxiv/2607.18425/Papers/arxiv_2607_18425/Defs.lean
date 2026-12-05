module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Marinescu, "Mutual Information
   second order expansion is the Pearson's chi-square statistic", arXiv:2607.18425,
   https://arxiv.org/abs/2607.18425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Second-Order Expansion of Mutual Information

This module defines the canonical contingency-table carriers, mutual information functional,
reduced $(IJ - 1)$-dimensional simplex parameterization, Hessian decomposition $H = A + B + C$,
multinomial covariance matrix $\Sigma$, and independence test statistics ($G_n^2$, $T_n^1$,
$T_n^2$, plug-in $T_n^{2,\mathrm{plug}}$, and Pearson's $\chi_n^2$) for an $I \times J$
two-way contingency table.

## Main declarations

* `Papers.«arxiv-2607.18425».IsJointProbTable` and `IsPosJointProbTable`: non-negative and
  strictly positive probability tables on `Fin I × Fin J`.
* `Papers.«arxiv-2607.18425».rowMarginal`, `colMarginal`, and `indepTable`: row marginals
  $p_{i*}$, column marginals $p_{*j}$, and product-of-marginals table $p^*_{ij} = p_{i*}p_{*j}$.
* `Papers.«arxiv-2607.18425».tableMI`: contingency-table mutual information
  $\mathrm{MI}(\bm{p}) = \sum_{i,j} p_{ij} \ln(p_{ij} / (p_{i*} p_{*j}))$, together with its
  identification with `InformationTheory.mutualInfo`.
* `Papers.«arxiv-2607.18425».ReducedCell`, `simplexExtend`, and `tangentExtend`: the
  $(IJ - 1)$-dimensional reduced cell coordinates omitting $(I, J)$ and affine simplex lifting.
* `Papers.«arxiv-2607.18425».hessianA`, `hessianB`, `hessianC`, and `miHessian`: the exact
  $(IJ - 1) \times (IJ - 1)$ Hessian matrix $H = A + B + C$ of mutual information.
* `Papers.«arxiv-2607.18425».multinomialCovMatrix`: the reduced multinomial covariance matrix
  $\Sigma = \mathrm{diag}(\bm{p}) - \bm{p}\bm{p}^\top$.
* `Papers.«arxiv-2607.18425».gSqStat`, `testStatOne`, `quadFormStat`, `testStatTwoPlugIn`,
  `pearsonChiSqStat`, and `miAcceptRegion`: the likelihood-ratio, mutual-information, and
  Pearson chi-square independence statistics and acceptance region.

## Source correspondence

* Section 2, Eq. (1) (`\label{eq: MI}`): `tableMI`, `ofReal_tableMI_eq_mutualInfo`.
* Section 2, Theorem 1 (`\label{eq:MI2order2}`): `quadFormStat`.
* Section 2, Eq. (3) (`\label{eq:H}`): `hessianA`, `hessianB`, `hessianC`, `miHessian`.
* Section 3 (`\label{sec:independence}`), Eqs. (4)–(10): `testStatOne`, `quadFormStat`,
  `testStatTwoPlugIn`, `miAcceptRegion`, `likelihoodRatio`, `gSqStat`, `pearsonChiSqStat`.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_18425

section TablePrimitives

variable {I J : ℕ}

/-- A probability table on `Fin I × Fin J` has non-negative entries summing to `1`. -/
def IsJointProbTable (p : Fin I × Fin J → ℝ) : Prop :=
  (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1

/-- Definitional unfolding of `IsJointProbTable`. -/
theorem isJointProbTable_def (p : Fin I × Fin J → ℝ) :
    IsJointProbTable p = ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) :=
  rfl

/-- Characterization of `IsJointProbTable`. -/
@[simp]
theorem isJointProbTable_iff (p : Fin I × Fin J → ℝ) :
    IsJointProbTable p ↔ (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 :=
  Iff.rfl

/-- A strictly positive probability table on `Fin I × Fin J` has strictly positive entries
summing to `1`. -/
def IsPosJointProbTable (p : Fin I × Fin J → ℝ) : Prop :=
  (∀ c, 0 < p c) ∧ ∑ c, p c = 1

/-- Definitional unfolding of `IsPosJointProbTable`. -/
theorem isPosJointProbTable_def (p : Fin I × Fin J → ℝ) :
    IsPosJointProbTable p = ((∀ c, 0 < p c) ∧ ∑ c, p c = 1) :=
  rfl

/-- Characterization of `IsPosJointProbTable`. -/
@[simp]
theorem isPosJointProbTable_iff (p : Fin I × Fin J → ℝ) :
    IsPosJointProbTable p ↔ (∀ c, 0 < p c) ∧ ∑ c, p c = 1 :=
  Iff.rfl

/-- Every strictly positive probability table is a probability table. -/
theorem IsPosJointProbTable.isJointProbTable {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) : IsJointProbTable p :=
  ⟨fun c ↦ (hp.1 c).le, hp.2⟩

/-- Row marginal $p_{i*} = \sum_{j=1}^J p_{ij}$ of a table `p` on `Fin I × Fin J`. -/
def rowMarginal (p : Fin I × Fin J → ℝ) (i : Fin I) : ℝ :=
  ∑ j : Fin J, p (i, j)

/-- Definitional unfolding of `rowMarginal`. -/
theorem rowMarginal_def (p : Fin I × Fin J → ℝ) (i : Fin I) :
    rowMarginal p i = ∑ j : Fin J, p (i, j) :=
  rfl

/-- Column marginal $p_{*j} = \sum_{i=1}^I p_{ij}$ of a table `p` on `Fin I × Fin J`. -/
def colMarginal (p : Fin I × Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ i : Fin I, p (i, j)

/-- Definitional unfolding of `colMarginal`. -/
theorem colMarginal_def (p : Fin I × Fin J → ℝ) (j : Fin J) :
    colMarginal p j = ∑ i : Fin I, p (i, j) :=
  rfl

/-- The sum of all row marginals equals the total sum of the table. -/
@[simp]
theorem sum_rowMarginal (p : Fin I × Fin J → ℝ) :
    ∑ i : Fin I, rowMarginal p i = ∑ c : Fin I × Fin J, p c := by
  simp only [rowMarginal_def, ← Fintype.sum_prod_type]

/-- The sum of all column marginals equals the total sum of the table. -/
@[simp]
theorem sum_colMarginal (p : Fin I × Fin J → ℝ) :
    ∑ j : Fin J, colMarginal p j = ∑ c : Fin I × Fin J, p c := by
  simp only [colMarginal_def, Fintype.sum_prod_type_right]

/-- Positivity of row marginals when `J` is nonzero and `p` is strictly positive. -/
theorem rowMarginal_pos [NeZero J] {p : Fin I × Fin J → ℝ}
    (hp : ∀ c, 0 < p c) (i : Fin I) : 0 < rowMarginal p i :=
  Finset.sum_pos (fun j _ ↦ hp (i, j)) Finset.univ_nonempty

/-- Positivity of column marginals when `I` is nonzero and `p` is strictly positive. -/
theorem colMarginal_pos [NeZero I] {p : Fin I × Fin J → ℝ}
    (hp : ∀ c, 0 < p c) (j : Fin J) : 0 < colMarginal p j :=
  Finset.sum_pos (fun i _ ↦ hp (i, j)) Finset.univ_nonempty

/-- Independence product-of-marginals table $p^*_{ij} = p_{i*} p_{*j}$. -/
def indepTable (p : Fin I × Fin J → ℝ) (c : Fin I × Fin J) : ℝ :=
  rowMarginal p c.1 * colMarginal p c.2

/-- Definitional unfolding of `indepTable`. -/
theorem indepTable_def (p : Fin I × Fin J → ℝ) (c : Fin I × Fin J) :
    indepTable p c = rowMarginal p c.1 * colMarginal p c.2 :=
  rfl

/-- Evaluation of `indepTable` at `(i, j)`. -/
@[simp]
theorem indepTable_apply (p : Fin I × Fin J → ℝ) (i : Fin I) (j : Fin J) :
    indepTable p (i, j) = rowMarginal p i * colMarginal p j :=
  rfl

/-- Row marginals of `indepTable p` agree with those of `p` whenever the total sum is `1`. -/
@[simp]
theorem rowMarginal_indepTable {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) (i : Fin I) :
    rowMarginal (indepTable p) i = rowMarginal p i := by
  simp only [rowMarginal_def, indepTable_apply, ← Finset.mul_sum]
  have hcol : ∑ j : Fin J, colMarginal p j = 1 := by rw [sum_colMarginal, hsum]
  rw [hcol, mul_one]

/-- Column marginals of `indepTable p` agree with those of `p` whenever the total sum is `1`. -/
@[simp]
theorem colMarginal_indepTable {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) (j : Fin J) :
    colMarginal (indepTable p) j = colMarginal p j := by
  simp only [colMarginal_def, indepTable_apply, ← Finset.sum_mul]
  have hrow : ∑ i : Fin I, rowMarginal p i = 1 := by rw [sum_rowMarginal, hsum]
  rw [hrow, one_mul]

/-- The independence product table of a probability table is a probability table. -/
theorem IsJointProbTable.indepTable {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) : IsJointProbTable (indepTable p) := by
  refine ⟨fun c ↦ mul_nonneg (Finset.sum_nonneg fun j _ ↦ hp.1 _)
    (Finset.sum_nonneg fun i _ ↦ hp.1 _), ?_⟩
  rw [← sum_rowMarginal]
  simp only [rowMarginal_indepTable hp.2, sum_rowMarginal, hp.2]

/-- The independence product table of a strictly positive probability table is strictly
positive. -/
theorem IsPosJointProbTable.indepTable [NeZero I] [NeZero J] {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) : IsPosJointProbTable (indepTable p) :=
  ⟨fun c ↦ mul_pos (rowMarginal_pos hp.1 c.1) (colMarginal_pos hp.1 c.2),
    hp.isJointProbTable.indepTable.2⟩

/-- Convert a probability table on `Fin I × Fin J` to the canonical `StdSimplex NNReal`. -/
def toStdSimplex (p : Fin I × Fin J → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) :
    StdSimplex NNReal (Fin I × Fin J) where
  weights := Finsupp.equivFunOnFinite.symm fun c ↦ Real.toNNReal (p c)
  nonneg := zero_le
  total := by
    ext
    simp only [NNReal.toReal_finsuppSum, NNReal.coe_one]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [hp0, hp1]

/-- Singleton weight of `toStdSimplex`. -/
@[simp]
theorem toStdSimplex_weights_apply (p : Fin I × Fin J → ℝ) (hp0 : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) (c : Fin I × Fin J) :
    ((toStdSimplex p hp0 hp1).weights c : ℝ) = p c := by
  simp [toStdSimplex, Real.coe_toNNReal _ (hp0 c)]

/-- Canonical discrete joint probability measure on `Fin I × Fin J` associated to `p`. -/
def toJointMeasure (p : Fin I × Fin J → ℝ) : Measure (Fin I × Fin J) :=
  ∑ c : Fin I × Fin J, ENNReal.ofReal (p c) • Measure.dirac c

/-- Singleton measure of `toJointMeasure`. -/
@[simp]
theorem toJointMeasure_singleton (p : Fin I × Fin J → ℝ) (c : Fin I × Fin J) :
    toJointMeasure p {c} = ENNReal.ofReal (p c) := by
  simp [toJointMeasure, Pi.single_apply]

/-- Real singleton measure of `toJointMeasure` for non-negative `p`. -/
@[simp]
theorem toJointMeasure_real_singleton {p : Fin I × Fin J → ℝ} (hp0 : ∀ c, 0 ≤ p c)
    (c : Fin I × Fin J) :
    (toJointMeasure p).real {c} = p c := by
  rw [Measure.real, toJointMeasure_singleton p c, ENNReal.toReal_ofReal (hp0 c)]

/-- `toJointMeasure p` is a probability measure whenever `IsJointProbTable p`. -/
theorem isProbabilityMeasure_toJointMeasure {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) : IsProbabilityMeasure (toJointMeasure p) where
  measure_univ := by
    simp [toJointMeasure, ← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hp.1 c), hp.2]

/-- First marginal measure of `toJointMeasure p` at singleton `{i}`. -/
@[simp]
theorem fst_toJointMeasure_singleton {p : Fin I × Fin J → ℝ} (hp0 : ∀ c, 0 ≤ p c) (i : Fin I) :
    (toJointMeasure p).fst {i} = ENNReal.ofReal (rowMarginal p i) := by
  rw [Measure.fst_apply (MeasurableSet.singleton i), ← Set.prod_univ]
  have hset : ({i} : Set (Fin I)) ×ˢ (Set.univ : Set (Fin J)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin J)), {(i, j)} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hset, measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ by simp [hne])
    (fun j _ ↦ MeasurableSet.singleton _)]
  simp only [toJointMeasure_singleton p, rowMarginal_def]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp0 (i, j))]

/-- Second marginal measure of `toJointMeasure p` at singleton `{j}`. -/
@[simp]
theorem snd_toJointMeasure_singleton {p : Fin I × Fin J → ℝ} (hp0 : ∀ c, 0 ≤ p c) (j : Fin J) :
    (toJointMeasure p).snd {j} = ENNReal.ofReal (colMarginal p j) := by
  rw [Measure.snd_apply (MeasurableSet.singleton j), ← Set.univ_prod]
  have hset : (Set.univ : Set (Fin I)) ×ˢ ({j} : Set (Fin J)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin I)), {(i, j)} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hset, measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ by simp [hne])
    (fun i _ ↦ MeasurableSet.singleton _)]
  simp only [toJointMeasure_singleton p, colMarginal_def]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 (i, j))]

/-- Product of marginal measures of `toJointMeasure p` at singleton `{(i, j)}`. -/
@[simp]
theorem fst_prod_snd_toJointMeasure_singleton {p : Fin I × Fin J → ℝ} (hp0 : ∀ c, 0 ≤ p c)
    (c : Fin I × Fin J) :
    ((toJointMeasure p).fst.prod (toJointMeasure p).snd) {c} =
      ENNReal.ofReal (indepTable p c) := by
  rcases c with ⟨i, j⟩
  have hrow : 0 ≤ rowMarginal p i := Finset.sum_nonneg fun _ _ ↦ hp0 _
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    fst_toJointMeasure_singleton hp0 i, snd_toJointMeasure_singleton hp0 j,
    indepTable_apply, ENNReal.ofReal_mul hrow]

end TablePrimitives

section MutualInformation

variable {I J : ℕ}

/-- Mutual information of a two-way contingency table `p` (Section 2, Eq. (1), `\label{eq: MI}`):
$$\mathrm{MI}(\bm{p}) = \sum_{i,j=1}^{I,J} p_{ij} \ln \frac{p_{ij}}{p_{i*} p_{*j}}.$$ -/
def tableMI (p : Fin I × Fin J → ℝ) : ℝ :=
  ∑ c : Fin I × Fin J, p c * Real.log (p c / indepTable p c)

/-- Definitional unfolding of `tableMI`. -/
theorem tableMI_def (p : Fin I × Fin J → ℝ) :
    tableMI p = ∑ c : Fin I × Fin J, p c * Real.log (p c / indepTable p c) :=
  rfl

/-- Mutual information vanishes identically at any independence product table `indepTable p`. -/
@[simp]
theorem tableMI_indepTable_eq_zero {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) :
    tableMI (indepTable p) = 0 := by
  simp only [tableMI_def, indepTable_def, rowMarginal_indepTable hsum, colMarginal_indepTable hsum]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : rowMarginal p c.1 * colMarginal p c.2 = 0
  · simp [hc]
  · rw [div_self hc, Real.log_one, mul_zero]

/-- For a strictly positive probability table `p`, `ENNReal.ofReal (tableMI p)` equals the
measure-theoretic mutual information `InformationTheory.mutualInfo (toJointMeasure p)`. -/
theorem ofReal_tableMI_eq_mutualInfo [NeZero I] [NeZero J] {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) :
    ENNReal.ofReal (tableMI p) = InformationTheory.mutualInfo (toJointMeasure p) := by
  let _ := isProbabilityMeasure_toJointMeasure hp.isJointProbTable
  have hp0 : ∀ c, 0 ≤ p c := fun c ↦ (hp.1 c).le
  have hν : ∀ c : Fin I × Fin J,
      ((toJointMeasure p).fst.prod (toJointMeasure p).snd) {c} ≠ 0 := by
    intro c
    rw [fst_prod_snd_toJointMeasure_singleton hp0 c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp.indepTable.1 c
  rw [InformationTheory.mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  congr 1
  have huniv1 : ((toJointMeasure p).fst.prod (toJointMeasure p).snd).real Set.univ = 1 := by
    simp [Measure.real]
  have huniv2 : (toJointMeasure p).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv1, huniv2, add_sub_cancel_right, tableMI_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toJointMeasure_real_singleton hp0 c, Measure.real,
    fst_prod_snd_toJointMeasure_singleton hp0 c,
    ENNReal.toReal_ofReal (hp.indepTable.1 c).le]

/-- Non-negativity of `tableMI` for strictly positive probability tables. -/
theorem tableMI_nonneg [NeZero I] [NeZero J] {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) : 0 ≤ tableMI p := by
  have h := ofReal_tableMI_eq_mutualInfo hp
  by_contra! hneg
  rw [ENNReal.ofReal_of_nonpos hneg.le] at h
  let _ := isProbabilityMeasure_toJointMeasure hp.isJointProbTable
  have hzero : toJointMeasure p = (toJointMeasure p).fst.prod (toJointMeasure p).snd :=
    (InformationTheory.mutualInfo_eq_zero_iff).mp h.symm
  have hpt : ∀ c, p c = indepTable p c := by
    intro c
    have hc := congr_arg (fun μ : Measure (Fin I × Fin J) ↦ μ {c}) hzero
    simp only [toJointMeasure_singleton p,
      fst_prod_snd_toJointMeasure_singleton (fun x ↦ (hp.1 x).le)] at hc
    exact (ENNReal.ofReal_eq_ofReal_iff (hp.1 c).le (hp.indepTable.1 c).le).mp hc
  have hmi0 : tableMI p = 0 := by
    simp only [tableMI_def]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [hpt c, div_self (hp.indepTable.1 c).ne', Real.log_one, mul_zero]
  linarith

/-- For a strictly positive probability table, `tableMI p = 0` holds if and only if
`p = indepTable p` (Section 3, line 329). -/
theorem tableMI_eq_zero_iff [NeZero I] [NeZero J] {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) :
    tableMI p = 0 ↔ ∀ c, p c = indepTable p c := by
  let _ := isProbabilityMeasure_toJointMeasure hp.isJointProbTable
  have hp0 : ∀ c, 0 ≤ p c := fun c ↦ (hp.1 c).le
  constructor
  · intro h0 c
    have hmi : InformationTheory.mutualInfo (toJointMeasure p) = 0 := by
      rw [← ofReal_tableMI_eq_mutualInfo hp, h0, ENNReal.ofReal_zero]
    have hmeas : toJointMeasure p = (toJointMeasure p).fst.prod (toJointMeasure p).snd :=
      InformationTheory.mutualInfo_eq_zero_iff.mp hmi
    have hc := congr_arg (fun μ : Measure (Fin I × Fin J) ↦ μ {c}) hmeas
    simp only [toJointMeasure_singleton p, fst_prod_snd_toJointMeasure_singleton hp0] at hc
    exact (ENNReal.ofReal_eq_ofReal_iff (hp.1 c).le (hp.indepTable.1 c).le).mp hc
  · intro hind
    simp only [tableMI_def]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [hind c, div_self (hp.indepTable.1 c).ne', Real.log_one, mul_zero]

end MutualInformation

section ReducedCoordinatesAndHessian

/-- The final row index `I - 1` of `Fin I`. -/
def lastRow (I : ℕ) [NeZero I] : Fin I :=
  ⟨I - 1, Nat.sub_lt (NeZero.pos I) Nat.one_pos⟩

/-- The final column index `J - 1` of `Fin J`. -/
def lastCol (J : ℕ) [NeZero J] : Fin J :=
  ⟨J - 1, Nat.sub_lt (NeZero.pos J) Nat.one_pos⟩

/-- The eliminated corner cell `(I - 1, J - 1)` of the `I × J` contingency table. -/
def lastCell (I J : ℕ) [NeZero I] [NeZero J] : Fin I × Fin J :=
  (lastRow I, lastCol J)

/-- The $(IJ - 1)$-element reduced cell index set $\{(i,j) \neq (I, J)\}$ used in the
non-singular simplex parameterization of the joint distribution (Section 2, Eq. (3)). -/
abbrev ReducedCell (I J : ℕ) [NeZero I] [NeZero J] :=
  {c : Fin I × Fin J // c ≠ lastCell I J}

/-- Cardinality of `ReducedCell I J` is `I * J - 1`. -/
theorem card_reducedCell (I J : ℕ) [NeZero I] [NeZero J] :
    Fintype.card (ReducedCell I J) = I * J - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_unique]

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- Restrict a table `v : Fin I × Fin J → ℝ` to the `IJ - 1` reduced cells. -/
def restrictCell (v : Fin I × Fin J → ℝ) (a : ReducedCell I J) : ℝ :=
  v a.1

/-- Evaluation of `restrictCell`. -/
@[simp]
theorem restrictCell_apply (v : Fin I × Fin J → ℝ) (a : ReducedCell I J) :
    restrictCell v a = v a.1 :=
  rfl

/-- Affine lifting of a vector `u : ReducedCell I J → ℝ` to a full `Fin I × Fin J → ℝ` table with
total sum `s`, setting the `(I - 1, J - 1)` entry to `s - ∑ a, u a`. -/
def affineLift (s : ℝ) (u : ReducedCell I J → ℝ) (c : Fin I × Fin J) : ℝ :=
  if hc : c = lastCell I J then s - ∑ a : ReducedCell I J, u a else u ⟨c, hc⟩

/-- Evaluation of `affineLift` at `lastCell I J`. -/
@[simp]
theorem affineLift_lastCell (s : ℝ) (u : ReducedCell I J → ℝ) :
    affineLift s u (lastCell I J) = s - ∑ a : ReducedCell I J, u a := by
  simp [affineLift]

/-- Evaluation of `affineLift` at a reduced cell `a`. -/
@[simp]
theorem affineLift_coe (s : ℝ) (u : ReducedCell I J → ℝ) (a : ReducedCell I J) :
    affineLift s u a.1 = u a := by
  simp [affineLift, a.2]

/-- Total sum of `affineLift s u` over all `I * J` cells equals `s`. -/
@[simp]
theorem sum_affineLift (s : ℝ) (u : ReducedCell I J → ℝ) :
    ∑ c : Fin I × Fin J, affineLift s u c = s := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun c ↦ affineLift s u c)
    (Finset.mem_univ (lastCell I J))
  rw [← hsplit, affineLift_lastCell]
  have herase : ∑ c ∈ Finset.univ.erase (lastCell I J), affineLift s u c =
      ∑ a : ReducedCell I J, u a := by
    refine Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_erase.mp hc).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
      (fun c hc ↦ affineLift_coe s u ⟨c, (Finset.mem_erase.mp hc).1⟩)
  rw [herase]
  ring

/-- Simplex extension `simplexExtend = affineLift 1` lifting `IJ - 1` reduced probabilities to a
full table summing to `1`. -/
abbrev simplexExtend (u : ReducedCell I J → ℝ) : Fin I × Fin J → ℝ :=
  affineLift 1 u

/-- Tangent extension `tangentExtend = affineLift 0` lifting `IJ - 1` reduced perturbations to a
zero-sum table. -/
abbrev tangentExtend (v : ReducedCell I J → ℝ) : Fin I × Fin J → ℝ :=
  affineLift 0 v

/-- Left-inverse property: `simplexExtend (restrictCell p) = p` whenever `∑ c, p c = 1`. -/
theorem simplexExtend_restrictCell {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) :
    simplexExtend (restrictCell p) = p := by
  ext c
  by_cases hc : c = lastCell I J
  · subst hc
    dsimp only [simplexExtend]
    rw [affineLift_lastCell]
    have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastCell I J))
    have herase : ∑ d ∈ Finset.univ.erase (lastCell I J), p d =
        ∑ a : ReducedCell I J, restrictCell p a := by
      refine Finset.sum_bij (fun d hd ↦ ⟨d, (Finset.mem_erase.mp hd).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    linarith
  · exact affineLift_coe 1 (restrictCell p) ⟨c, hc⟩

/-- Left-inverse property: `tangentExtend (restrictCell d) = d` whenever `∑ c, d c = 0`. -/
theorem tangentExtend_restrictCell {d : Fin I × Fin J → ℝ} (hsum : ∑ c, d c = 0) :
    tangentExtend (restrictCell d) = d := by
  ext c
  by_cases hc : c = lastCell I J
  · subst hc
    dsimp only [tangentExtend]
    rw [affineLift_lastCell]
    have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ (lastCell I J))
    have herase : ∑ e ∈ Finset.univ.erase (lastCell I J), d e =
        ∑ a : ReducedCell I J, restrictCell d a := by
      refine Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_erase.mp he).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    linarith
  · exact affineLift_coe 0 (restrictCell d) ⟨c, hc⟩

/-- First summand $A$ of the mutual information Hessian $H = A + B + C$ (Section 2, Eq. (3)):
$$A_{(i,j),(s,t)} = \frac{\delta_{(i,j),(s,t)}}{p_{ij}} - \frac{\delta_{i,s}}{p_{i*}} -
\frac{\delta_{j,t}}{p_{*j}}.$$ -/
def hessianA (p : Fin I × Fin J → ℝ) :
    Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
  Matrix.of fun a b ↦
    (if a = b then (p a.1)⁻¹ else 0) -
      (if a.1.1 = b.1.1 then (rowMarginal p a.1.1)⁻¹ else 0) -
      (if a.1.2 = b.1.2 then (colMarginal p a.1.2)⁻¹ else 0)

/-- Entrywise evaluation of `hessianA`. -/
@[simp]
theorem hessianA_apply (p : Fin I × Fin J → ℝ) (a b : ReducedCell I J) :
    hessianA p a b =
      (if a = b then (p a.1)⁻¹ else 0) -
        (if a.1.1 = b.1.1 then (rowMarginal p a.1.1)⁻¹ else 0) -
        (if a.1.2 = b.1.2 then (colMarginal p a.1.2)⁻¹ else 0) :=
  rfl

/-- Rank-one row-constant summand $B$ of the mutual information Hessian $H = A + B + C$
(Section 2, Eq. (3)):
$$B_{(i,j),(s,t)} = \frac{1}{p_{IJ}} - \frac{1}{p_{I*}} - \frac{1}{p_{*J}} +
\frac{\delta_{s,I}}{p_{I*}} + \frac{\delta_{t,J}}{p_{*J}}.$$ -/
def hessianB (p : Fin I × Fin J → ℝ) :
    Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
  Matrix.of fun _ b ↦
    (p (lastCell I J))⁻¹ - (rowMarginal p (lastRow I))⁻¹ - (colMarginal p (lastCol J))⁻¹ +
      (if b.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) +
      (if b.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0)

/-- Entrywise evaluation of `hessianB`. -/
@[simp]
theorem hessianB_apply (p : Fin I × Fin J → ℝ) (a b : ReducedCell I J) :
    hessianB p a b =
      (p (lastCell I J))⁻¹ - (rowMarginal p (lastRow I))⁻¹ - (colMarginal p (lastCol J))⁻¹ +
        (if b.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) +
        (if b.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) :=
  rfl

/-- Rank-one column-constant summand $C = B^\top$ of the mutual information Hessian
$H = A + B + C$ (Section 2, Eq. (3)):
$$C_{(i,j),(s,t)} = \frac{\delta_{i,I}}{p_{I*}} + \frac{\delta_{j,J}}{p_{*J}}.$$ -/
def hessianC (p : Fin I × Fin J → ℝ) :
    Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
  Matrix.of fun a _ ↦
    (if a.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) +
      (if a.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0)

/-- Entrywise evaluation of `hessianC`. -/
@[simp]
theorem hessianC_apply (p : Fin I × Fin J → ℝ) (a b : ReducedCell I J) :
    hessianC p a b =
      (if a.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) +
        (if a.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) :=
  rfl

/-- The $(IJ - 1) \times (IJ - 1)$ Hessian matrix $H = A + B + C$ of mutual information
evaluated at `p` (Section 2, Eq. (3), `\label{eq:H}`). -/
def miHessian (p : Fin I × Fin J → ℝ) :
    Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
  hessianA p + hessianB p + hessianC p

/-- Definitional unfolding of `miHessian`. -/
theorem miHessian_def (p : Fin I × Fin J → ℝ) :
    miHessian p = hessianA p + hessianB p + hessianC p :=
  rfl

/-- Covariance matrix $\Sigma = \mathrm{diag}(\bm{p}) - \bm{p}\bm{p}^\top$ of
$\sqrt{n}\hat{\bm{p}}_n$ restricted to the $(IJ - 1)$ reduced cells
(Section 2, Theorem 1). -/
def multinomialCovMatrix (p : Fin I × Fin J → ℝ) :
    Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
  Matrix.diagonal (restrictCell p) - Matrix.vecMulVec (restrictCell p) (restrictCell p)

/-- Entrywise evaluation of `multinomialCovMatrix`. -/
@[simp]
theorem multinomialCovMatrix_apply (p : Fin I × Fin J → ℝ) (a b : ReducedCell I J) :
    multinomialCovMatrix p a b =
      (if a = b then p a.1 else 0) - p a.1 * p b.1 := by
  simp [multinomialCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

end ReducedCoordinatesAndHessian

section BasicStatistics

variable {I J : ℕ}

/-- Empirical frequency table $\hat{p}_{ij} = n_{ij} / n$ for cell counts `counts`. -/
def empiricalTable (n : ℕ) (counts : Fin I × Fin J → ℕ) (c : Fin I × Fin J) : ℝ :=
  (counts c : ℝ) / (n : ℝ)

/-- Evaluation of `empiricalTable`. -/
@[simp]
theorem empiricalTable_apply (n : ℕ) (counts : Fin I × Fin J → ℕ) (c : Fin I × Fin J) :
    empiricalTable n counts c = (counts c : ℝ) / (n : ℝ) :=
  rfl

/-- Total sum of `empiricalTable n counts` equals `1` when `0 < n` and counts sum to `n`. -/
theorem sum_empiricalTable {n : ℕ} (hn : 0 < n) {counts : Fin I × Fin J → ℕ}
    (hsum : ∑ c, counts c = n) :
    ∑ c, empiricalTable n counts c = 1 := by
  simp only [empiricalTable_apply, ← Finset.sum_div]
  have hcast : (∑ c, (counts c : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Empirical row marginal count $n_{i*} = \sum_j n_{ij}$. -/
def rowCount (counts : Fin I × Fin J → ℕ) (i : Fin I) : ℕ :=
  ∑ j : Fin J, counts (i, j)

/-- Empirical column marginal count $n_{*j} = \sum_i n_{ij}$. -/
def colCount (counts : Fin I × Fin J → ℕ) (j : Fin J) : ℕ :=
  ∑ i : Fin I, counts (i, j)

/-- Row marginal of `empiricalTable n counts` equals `rowCount counts i / n`. -/
@[simp]
theorem rowMarginal_empiricalTable (n : ℕ) (counts : Fin I × Fin J → ℕ) (i : Fin I) :
    rowMarginal (empiricalTable n counts) i = (rowCount counts i : ℝ) / (n : ℝ) := by
  simp [rowMarginal_def, rowCount, empiricalTable_apply, Finset.sum_div]

/-- Column marginal of `empiricalTable n counts` equals `colCount counts j / n`. -/
@[simp]
theorem colMarginal_empiricalTable (n : ℕ) (counts : Fin I × Fin J → ℕ) (j : Fin J) :
    colMarginal (empiricalTable n counts) j = (colCount counts j : ℝ) / (n : ℝ) := by
  simp [colMarginal_def, colCount, empiricalTable_apply, Finset.sum_div]

/-- Multinomial likelihood ratio $\Lambda$ for independence testing (Section 3.1, Eq. (7)):
$$\Lambda = \frac{\prod_{i,j} (n_{i*} n_{*j})^{n_{ij}}}{n^n \prod_{i,j} n_{ij}^{n_{ij}}}.$$ -/
def likelihoodRatio (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  (∏ c : Fin I × Fin J, ((rowCount counts c.1 * colCount counts c.2 : ℝ) ^ counts c)) /
    ((n : ℝ) ^ n * ∏ c : Fin I × Fin J, ((counts c : ℝ) ^ counts c))

/-- Log-likelihood ratio independence test statistic $G_n^2 = -2 \ln \Lambda$
(Section 3.1, Eq. (8)). -/
def gSqStat (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  -2 * Real.log (likelihoodRatio n counts)

/-- First mutual-information independence test statistic
$T_n^1 = 2n(\mathrm{MI}(\hat{\bm{p}}_n) - \mathrm{MI}(\bm{p}_{H_0}))$
(Section 3, Eq. (5)). -/
def testStatOne (n : ℕ) (p0 : Fin I × Fin J → ℝ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  2 * (n : ℝ) * (tableMI (empiricalTable n counts) - tableMI p0)

/-- Pearson's chi-square statistic for independence (Section 3.1, Eq. (10)):
$$\chi_n^2 = \sum_{i,j} \frac{(n\hat{p}_{ij} - n\hat{p}_{i*}\hat{p}_{*j})^2}
{n\hat{p}_{i*}\hat{p}_{*j}}.$$ -/
def pearsonChiSqStat (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  let pHat := empiricalTable n counts
  let pHat0 := indepTable pHat
  ∑ c : Fin I × Fin J,
    ((n : ℝ) * pHat c - (n : ℝ) * pHat0 c) ^ 2 / ((n : ℝ) * pHat0 c)

/-- Acceptance region $R_0 = \{ T_n^1 \in \mathbb{R} : T_n^1 \le q_{1 - \alpha} \}$ for the
mutual information independence test at significance level $\alpha$ (Section 3, line 372). -/
def miAcceptRegion (I J : ℕ) (α : ℝ) : Set (Fin I × Fin J → ℕ) :=
  chiSquaredAcceptSet (((I - 1) * (J - 1) : ℕ) : ℝ) α
    (fun counts ↦ 2 * ((∑ c, counts c : ℕ) : ℝ) *
      tableMI (empiricalTable (∑ c, counts c) counts))

/-- Membership characterization for `miAcceptRegion`. -/
@[simp]
theorem mem_miAcceptRegion_iff (I J : ℕ) (α : ℝ) (counts : Fin I × Fin J → ℕ) :
    counts ∈ miAcceptRegion I J α ↔
      2 * ((∑ c, counts c : ℕ) : ℝ) * tableMI (empiricalTable (∑ c, counts c) counts) ≤
        (chiSquaredMeasure (((I - 1) * (J - 1) : ℕ) : ℝ)).quantile (1 - α) :=
  Iff.rfl

end BasicStatistics

section QuadraticStatistics

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- Second mutual-information quadratic-form statistic
$B_n = n(\hat{\bm{p}}_n - \bm{p})^\top H\big|_{\bm{p}} (\hat{\bm{p}}_n - \bm{p})$
(Section 2, Theorem 1, `\label{eq:MI2order2}`, and Section 3, Eq. (6)). -/
def quadFormStat (n : ℕ) (p : Fin I × Fin J → ℝ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  let d : EuclideanSpace ℝ (ReducedCell I J) :=
    WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))
  (n : ℝ) * ⟪d, (miHessian p).toEuclideanLin d⟫

/-- Definitional unfolding of `quadFormStat`. -/
theorem quadFormStat_def (n : ℕ) (p : Fin I × Fin J → ℝ) (counts : Fin I × Fin J → ℕ) :
    quadFormStat n p counts =
      (n : ℝ) * ⟪WithLp.toLp 2 (restrictCell (empiricalTable n counts - p)),
        (miHessian p).toEuclideanLin
          (WithLp.toLp 2 (restrictCell (empiricalTable n counts - p)))⟫ :=
  rfl

/-- Plug-in version of $T_n^2$ substituting
$\hat{\bm{p}}_{H_0} = \mathrm{indepTable}\,\hat{\bm{p}}_n$ for $\bm{p}_{H_0}$
(Section 3, line 374 and Appendix A, `\label{ap:godCalculus}`):
$$T_n^{2,\mathrm{plug}} = n(\hat{\bm{p}}_n - \hat{\bm{p}}_n^*)^\top
H\big|_{\hat{\bm{p}}_n^*} (\hat{\bm{p}}_n - \hat{\bm{p}}_n^*).$$ -/
def testStatTwoPlugIn (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
  let pHat := empiricalTable n counts
  let pHat0 := indepTable pHat
  let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (pHat - pHat0))
  (n : ℝ) * ⟪d, (miHessian pHat0).toEuclideanLin d⟫

end QuadraticStatistics

end Papers.arxiv_2607_18425
