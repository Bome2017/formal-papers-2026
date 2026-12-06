module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Richter, Adi Ben-Ari, Tom Talpir, Elad
   Schneidman, "Sample complexity bounds for the Jensen-Shannon divergence", arXiv:2607.06270
   (v1), https://arxiv.org/abs/2607.06270. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Papers.arxiv_2607_06270.DivergenceInequalities

import Mathlib.Algebra.BigOperators.Pi

/-!
# Binary Hypothesis Testing, LLR Sample Complexity, and Lin's Single-Sample Bound

This module formalizes binary hypothesis testing on finite alphabets $X$ from $N$ i.i.d.
observations using `ProbabilityTheory.prodPMF`, together with the Neyman–Pearson optimality of the
log-likelihood-ratio (LLR) classifier via `ProbabilityTheory.npTest`, Theorem 1 (`main.tex:87-94`),
and Lin's single-sample Bayes error bound (Eq. `(29)`, `main.tex:271-274`) from `main.tex`
(`arXiv:2607.06270v1`).

## Main declarations

- `Papers.arxiv_2607_06270.rejectRegionQ`, `Papers.arxiv_2607_06270.rejectRegionP`,
  `Papers.arxiv_2607_06270.typeIError`, `Papers.arxiv_2607_06270.typeIIError`,
  `Papers.arxiv_2607_06270.bayesError`, `Papers.arxiv_2607_06270.IsBayesOptimalClassifier`:
  rejection regions, Type-I and Type-II error probabilities on `prodPMF`, uniform-prior Bayes
  error rate, and Bayes optimality.
- `Papers.arxiv_2607_06270.typeIError_eq_testPower`,
  `Papers.arxiv_2607_06270.typeIIError_eq_one_sub_testPower`,
  `Papers.arxiv_2607_06270.isMostPowerfulTest_llrClassifier`: bridges to
  `ProbabilityTheory.testPower`, `ProbabilityTheory.npTest`, and
  `ProbabilityTheory.IsMostPowerfulTest`.
- `Papers.arxiv_2607_06270.llrSum`, `Papers.arxiv_2607_06270.llrClassifier`,
  `Papers.arxiv_2607_06270.bayesError_llrClassifier_eq_half_sum_min`,
  `Papers.arxiv_2607_06270.isBayesOptimalClassifier_llrClassifier`: exact LLR Bayes error and
  Bayes optimality.
- `Papers.arxiv_2607_06270.bayesError_llrClassifier_le_exp_neg_chernoffInfo`,
  `Papers.arxiv_2607_06270.bayesError_llrClassifier_le_exp_neg_jsDiv2`,
  `Papers.arxiv_2607_06270.bayesError_llrClassifier_le_of_sample_complexity`: Chernoff bound
  (Eq. `(8)`, `main.tex:99-102`), Corollary 1 (Eq. `(22)`, `main.tex:221-224`), and Theorem 1
  (Eq. `(7)`, `main.tex:87-94`).
- `Papers.arxiv_2607_06270.singleLlrClassifier`, `Papers.arxiv_2607_06270.singleTypeIError`,
  `Papers.arxiv_2607_06270.singleTypeIIError`, `Papers.arxiv_2607_06270.singleBayesError`,
  `Papers.arxiv_2607_06270.IsBayesOptimalSingleClassifier`,
  `Papers.arxiv_2607_06270.singleBayesError_le_half_one_sub_jsDiv2`: single-sample Bayes
  error and Lin's bound $p_e \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$
  (Eq. `(29)`, `main.tex:271-274`).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.06270v1`):

- Equations `(3)`–`(5)` and Bayes error definition (`main.tex:59-77`):
  `rejectRegionQ`, `rejectRegionP`, `typeIError`, `typeIIError`, `bayesError`,
  `half_sum_min_le_bayesError`, `IsBayesOptimalClassifier`.
- Equation `(6)` and Neyman–Pearson lemma (`main.tex:78-83`):
  `llrSum`, `llrClassifier`, `bayesError_llrClassifier_eq_half_sum_min`,
  `isBayesOptimalClassifier_llrClassifier`, `isMostPowerfulTest_llrClassifier`.
- Equation `(8)` (`main.tex:98-108`):
  `bayesError_llrClassifier_le_exp_neg_chernoffDiv`,
  `bayesError_llrClassifier_le_exp_neg_chernoffInfo`.
- Corollary 1 (`main.tex:209-231`) and Theorem 1 (`main.tex:87-94`):
  `bayesError_llrClassifier_le_exp_neg_jsDiv2`, `exp_neg_mul_jsDiv2_le_iff`,
  `bayesError_llrClassifier_le_of_sample_complexity`.
- Equation `(29)` (`main.tex:270-274`):
  `singleLlrClassifier`, `singleTypeIError`, `singleTypeIIError`, `singleBayesError`,
  `IsBayesOptimalSingleClassifier`, `singleBayesError_le_half_one_sub_jsDiv2`.

## Formalization Notes

- Finite discrete alphabet `[Fintype X]` makes the paper's finite-sum error probabilities
  (Eq. `(4)`, `main.tex:64-67`) explicit.
- Theorem 1 (`bayesError_llrClassifier_le_of_sample_complexity`, `main.tex:87-94`) adds the
  explicit distinctness guard `P ≠ Q` so that $d = D_{\mathrm{JS}}(P, Q) > 0$ in the denominator
  of Eq. `(7)` (`main.tex:91`); at $P = Q$, $d = 0$ and $p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) =
  \frac{1}{2}$. See `README.md#formalization-notes`.
-/

public section

open InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2607_06270

/-! ### Binary hypothesis testing from i.i.d. samples on `ProbabilityTheory.prodPMF` -/

section HypothesisTesting

variable {X : Type*} {N : ℕ}

private lemma sum_prod_const [Fintype X] (N : ℕ) (g : X → ℝ) :
    (∑ x : Fin N → X, ∏ i : Fin N, g (x i)) = (∑ y : X, g y) ^ N := by
  have hpi : (∏ _ : Fin N, ∑ y : X, g y) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin N ↦ (Finset.univ : Finset X)),
        ∏ i : Fin N, g (x i) :=
    Finset.prod_univ_sum (fun _ : Fin N ↦ (Finset.univ : Finset X)) (fun _ y ↦ g y)
  rw [Fintype.piFinset_univ] at hpi
  rw [← hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The $H_0$-rejection region $R_Q = \{x \in X^N \mid C(x) = \mathrm{true}\}$ on which a binary
classifier $C : (\mathrm{Fin}\,N \to X) \to \mathrm{Bool}$ decides in favor of $Q$. -/
def rejectRegionQ [Fintype X] (C : (Fin N → X) → Bool) : Finset (Fin N → X) :=
  Finset.univ.filter (fun x ↦ C x = true)

/-- Unfolding formula for `rejectRegionQ`. -/
theorem rejectRegionQ_def [Fintype X] (C : (Fin N → X) → Bool) :
    rejectRegionQ C = Finset.univ.filter (fun x ↦ C x = true) := by
  rfl

/-- Membership characterization for `rejectRegionQ`. -/
@[simp, grind =]
theorem mem_rejectRegionQ [Fintype X] {C : (Fin N → X) → Bool} {x : Fin N → X} :
    x ∈ rejectRegionQ C ↔ C x = true := by
  simp [rejectRegionQ_def]

/-- The $H_1$-rejection region $R_P = \{x \in X^N \mid C(x) = \mathrm{false}\}$ on which a binary
classifier $C : (\mathrm{Fin}\,N \to X) \to \mathrm{Bool}$ decides in favor of $P$. -/
def rejectRegionP [Fintype X] (C : (Fin N → X) → Bool) : Finset (Fin N → X) :=
  Finset.univ.filter (fun x ↦ C x = false)

/-- Unfolding formula for `rejectRegionP`. -/
theorem rejectRegionP_def [Fintype X] (C : (Fin N → X) → Bool) :
    rejectRegionP C = Finset.univ.filter (fun x ↦ C x = false) := by
  rfl

/-- Membership characterization for `rejectRegionP`. -/
@[simp, grind =]
theorem mem_rejectRegionP [Fintype X] {C : (Fin N → X) → Bool} {x : Fin N → X} :
    x ∈ rejectRegionP C ↔ C x = false := by
  simp [rejectRegionP_def]

/-- The rejection regions `rejectRegionQ C` and `rejectRegionP C` of any classifier $C$ are
disjoint. -/
theorem disjoint_rejectRegionQ_rejectRegionP [Fintype X] (C : (Fin N → X) → Bool) :
    Disjoint (rejectRegionQ C) (rejectRegionP C) := by
  rw [rejectRegionQ_def, rejectRegionP_def, Finset.disjoint_filter]
  intro x _ h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

private lemma sum_rejectRegionQ_add_sum_rejectRegionP [Fintype X] (C : (Fin N → X) → Bool)
    (f : (Fin N → X) → ℝ) :
    (∑ x ∈ rejectRegionQ C, f x) + (∑ x ∈ rejectRegionP C, f x) = ∑ x : Fin N → X, f x := by
  rw [rejectRegionQ_def, rejectRegionP_def]
  have heq : Finset.univ.filter (fun x ↦ C x = false) =
      Finset.univ.filter (fun x ↦ ¬ (C x = true)) := by
    ext x; simp
  rw [heq, Finset.sum_filter_add_sum_filter_not]

/-- The Type-I error probability $\alpha(C) = \sum_{x \in R_Q} P^{\otimes N}(x)$ of a binary
classifier $C$ under $H_0 : P$, evaluated via `ProbabilityTheory.prodPMF`. -/
noncomputable def typeIError [Fintype X] (P : PMF X) (C : (Fin N → X) → Bool) : ℝ :=
  ∑ x ∈ rejectRegionQ C, (prodPMF (fun _ : Fin N ↦ P) x).toReal

/-- Unfolding formula for `typeIError`. -/
theorem typeIError_def [Fintype X] (P : PMF X) (C : (Fin N → X) → Bool) :
    typeIError P C = ∑ x ∈ rejectRegionQ C, (prodPMF (fun _ : Fin N ↦ P) x).toReal := by
  rfl

/-- Nonnegativity of `typeIError`. -/
theorem typeIError_nonneg [Fintype X] (P : PMF X) (C : (Fin N → X) → Bool) :
    0 ≤ typeIError P C :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `typeIError P C ≤ 1`. -/
theorem typeIError_le_one [Fintype X] (P : PMF X) (C : (Fin N → X) → Bool) :
    typeIError P C ≤ 1 := by
  rw [typeIError_def, ← (prodPMF (fun _ : Fin N ↦ P)).sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- The Type-II error probability $\beta(C) = \sum_{x \in R_P} Q^{\otimes N}(x)$ of a binary
classifier $C$ under $H_1 : Q$, evaluated via `ProbabilityTheory.prodPMF`. -/
noncomputable def typeIIError [Fintype X] (Q : PMF X) (C : (Fin N → X) → Bool) : ℝ :=
  ∑ x ∈ rejectRegionP C, (prodPMF (fun _ : Fin N ↦ Q) x).toReal

/-- Unfolding formula for `typeIIError`. -/
theorem typeIIError_def [Fintype X] (Q : PMF X) (C : (Fin N → X) → Bool) :
    typeIIError Q C = ∑ x ∈ rejectRegionP C, (prodPMF (fun _ : Fin N ↦ Q) x).toReal := by
  rfl

/-- Nonnegativity of `typeIIError`. -/
theorem typeIIError_nonneg [Fintype X] (Q : PMF X) (C : (Fin N → X) → Bool) :
    0 ≤ typeIIError Q C :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `typeIIError Q C ≤ 1`. -/
theorem typeIIError_le_one [Fintype X] (Q : PMF X) (C : (Fin N → X) → Bool) :
    typeIIError Q C ≤ 1 := by
  rw [typeIIError_def, ← (prodPMF (fun _ : Fin N ↦ Q)).sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- The uniform-prior Bayes probability of error
$p_e^{(N)}(C) = \frac{1}{2}\alpha(C) + \frac{1}{2}\beta(C)$. -/
noncomputable def bayesError [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) : ℝ :=
  (1 / 2 : ℝ) * typeIError P C + (1 / 2 : ℝ) * typeIIError Q C

/-- Unfolding formula for `bayesError`. -/
theorem bayesError_def [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) :
    bayesError P Q C = (1 / 2 : ℝ) * typeIError P C + (1 / 2 : ℝ) * typeIIError Q C := by
  rfl

/-- Nonnegativity of `bayesError`. -/
theorem bayesError_nonneg [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) :
    0 ≤ bayesError P Q C :=
  add_nonneg (mul_nonneg (by norm_num) (typeIError_nonneg P C))
    (mul_nonneg (by norm_num) (typeIIError_nonneg Q C))

/-- Upper bound `bayesError P Q C ≤ 1`. -/
theorem bayesError_le_one [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) :
    bayesError P Q C ≤ 1 := by
  rw [bayesError_def]
  linarith [typeIError_le_one P C, typeIIError_le_one Q C]

/-- Bridge between `typeIError` and `ProbabilityTheory.testPower` on the discrete measurable space
`⊤` over `Fin N → X`. -/
theorem typeIError_eq_testPower [Fintype X] (P : PMF X) (C : (Fin N → X) → Bool) :
    typeIError P C =
      @testPower (Fin N → X) ⊤ ((rejectRegionQ C : Set (Fin N → X)).indicator 1)
        (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ P))) := by
  let _ : MeasurableSpace (Fin N → X) := ⊤
  have _ : MeasurableSingletonClass (Fin N → X) := ⟨fun _ ↦ trivial⟩
  rw [testPower_indicator_one (by trivial), Measure.real,
    (prodPMF (fun _ : Fin N ↦ P)).toMeasure_apply_finset (rejectRegionQ C),
    ENNReal.toReal_sum fun x _ ↦ (prodPMF (fun _ : Fin N ↦ P)).apply_ne_top x, typeIError_def]

/-- Bridge between `typeIIError` and `1 - ProbabilityTheory.testPower` on the discrete measurable
space `⊤` over `Fin N → X`. -/
theorem typeIIError_eq_one_sub_testPower [Fintype X] (Q : PMF X) (C : (Fin N → X) → Bool) :
    typeIIError Q C =
      1 - @testPower (Fin N → X) ⊤ ((rejectRegionQ C : Set (Fin N → X)).indicator 1)
        (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ Q))) := by
  let _ : MeasurableSpace (Fin N → X) := ⊤
  have _ : MeasurableSingletonClass (Fin N → X) := ⟨fun _ ↦ trivial⟩
  rw [testPower_indicator_one (by trivial), Measure.real,
    (prodPMF (fun _ : Fin N ↦ Q)).toMeasure_apply_finset (rejectRegionQ C),
    ENNReal.toReal_sum fun x _ ↦ (prodPMF (fun _ : Fin N ↦ Q)).apply_ne_top x, typeIIError_def]
  have hsum := sum_rejectRegionQ_add_sum_rejectRegionP C
    (fun x ↦ (prodPMF (fun _ : Fin N ↦ Q) x).toReal)
  rw [(prodPMF (fun _ : Fin N ↦ Q)).sum_toReal_eq_one] at hsum
  linarith

/-- Fundamental lower bound on the Bayes probability of error of any classifier $C$:
$\frac{1}{2} \sum_{x \in X^N} \min(P^{\otimes N}(x), Q^{\otimes N}(x)) \le p_e^{(N)}(C)$. -/
theorem half_sum_min_le_bayesError [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) :
    (1 / 2 : ℝ) * (∑ x : Fin N → X,
        min (prodPMF (fun _ : Fin N ↦ P) x).toReal (prodPMF (fun _ : Fin N ↦ Q) x).toReal) ≤
      bayesError P Q C := by
  rw [bayesError_def, typeIError_def, typeIIError_def, ← mul_add,
    ← sum_rejectRegionQ_add_sum_rejectRegionP C
      (fun x ↦ min (prodPMF (fun _ : Fin N ↦ P) x).toReal
        (prodPMF (fun _ : Fin N ↦ Q) x).toReal)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact Finset.sum_le_sum fun x _ ↦ min_le_left _ _
  · exact Finset.sum_le_sum fun x _ ↦ min_le_right _ _

/-- A classifier $C : (\mathrm{Fin}\,N \to X) \to \mathrm{Bool}$ is Bayes-optimal for $P$ and $Q$
under a uniform prior if it minimizes `bayesError P Q` over all classifiers on
$\mathrm{Fin}\,N \to X$. -/
def IsBayesOptimalClassifier [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) : Prop :=
  ∀ C' : (Fin N → X) → Bool, bayesError P Q C ≤ bayesError P Q C'

/-- Unfolding formula for `IsBayesOptimalClassifier`. -/
theorem isBayesOptimalClassifier_def [Fintype X] (P Q : PMF X) (C : (Fin N → X) → Bool) :
    IsBayesOptimalClassifier P Q C =
      (∀ C' : (Fin N → X) → Bool, bayesError P Q C ≤ bayesError P Q C') := by
  rfl

/-- Characterization of `IsBayesOptimalClassifier`. -/
@[simp, grind =]
theorem isBayesOptimalClassifier_iff [Fintype X] {P Q : PMF X} {C : (Fin N → X) → Bool} :
    IsBayesOptimalClassifier P Q C ↔
      ∀ C' : (Fin N → X) → Bool, bayesError P Q C ≤ bayesError P Q C' :=
  Iff.rfl

end HypothesisTesting

/-! ### LLR classifier, Neyman–Pearson optimality, Chernoff bound, and $O(1/d)$ complexity -/

section LlrClassifier

variable {X : Type*} {N : ℕ}

/-- The $N$-sample log-likelihood-ratio statistic
$\sum_{i=1}^N \log \frac{Q(x_i)}{P(x_i)}$. -/
noncomputable def llrSum (P Q : PMF X) (x : Fin N → X) : ℝ :=
  ∑ i : Fin N, Real.log ((Q (x i)).toReal / (P (x i)).toReal)

/-- Unfolding formula for `llrSum`. -/
theorem llrSum_def (P Q : PMF X) :
    llrSum (N := N) P Q = fun x ↦ ∑ i : Fin N, Real.log ((Q (x i)).toReal / (P (x i)).toReal) := by
  rfl

/-- Pointwise evaluation of `llrSum`. -/
@[simp, grind =]
theorem llrSum_apply (P Q : PMF X) (x : Fin N → X) :
    llrSum P Q x = ∑ i : Fin N, Real.log ((Q (x i)).toReal / (P (x i)).toReal) := by
  rfl

/-- Equation `(6)` (`main.tex:79`): the log-likelihood-ratio classifier
$\mathcal{C}_{\mathrm{LLR}}(x) =
\mathbb{1}\bigl[\sum_{i=1}^N \log \frac{Q(x_i)}{P(x_i)} > 0\bigr]$. -/
noncomputable def llrClassifier (P Q : PMF X) (x : Fin N → X) : Bool :=
  decide (0 < llrSum P Q x)

/-- Unfolding formula for `llrClassifier`. -/
theorem llrClassifier_def (P Q : PMF X) :
    llrClassifier (N := N) P Q = fun x ↦ decide (0 < llrSum P Q x) := by
  rfl

/-- `llrClassifier P Q x = true` if and only if `0 < llrSum P Q x`. -/
@[simp, grind =]
theorem llrClassifier_eq_true_iff {P Q : PMF X} {x : Fin N → X} :
    llrClassifier P Q x = true ↔ 0 < llrSum P Q x := by
  rw [llrClassifier_def, decide_eq_true_iff]

/-- `llrClassifier P Q x = false` if and only if `llrSum P Q x ≤ 0`. -/
@[simp, grind =]
theorem llrClassifier_eq_false_iff {P Q : PMF X} {x : Fin N → X} :
    llrClassifier P Q x = false ↔ llrSum P Q x ≤ 0 := by
  rw [llrClassifier_def, decide_eq_false_iff_not, not_lt]

private lemma toReal_pos_of_support_eq_univ {Z : Type*} {μ : PMF Z} (hμ : μ.support = Set.univ)
    (z : Z) : 0 < (μ z).toReal :=
  ENNReal.toReal_pos ((μ.mem_support_iff z).mp (hμ ▸ Set.mem_univ z)) (μ.apply_ne_top z)

private lemma support_prodPMF_eq_univ [Fintype X] {P : PMF X} (hP : P.support = Set.univ) :
    (prodPMF (fun _ : Fin N ↦ P)).support = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, ne_eq]
  intro hx
  have hpos : 0 < (prodPMF (fun _ : Fin N ↦ P) x).toReal := by
    rw [toReal_prodPMF_apply]
    exact Finset.prod_pos fun i _ ↦ toReal_pos_of_support_eq_univ hP (x i)
  rw [hx, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For full-support distributions $P$ and $Q$, the log-likelihood-ratio sum equals
$\log \frac{Q^{\otimes N}(x)}{P^{\otimes N}(x)}$. -/
theorem llrSum_eq_log_div_prodPMF [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) (x : Fin N → X) :
    llrSum P Q x =
      Real.log ((prodPMF (fun _ : Fin N ↦ Q) x).toReal /
        (prodPMF (fun _ : Fin N ↦ P) x).toReal) := by
  rw [llrSum_apply, toReal_prodPMF_apply, toReal_prodPMF_apply, ← Finset.prod_div_distrib,
    Real.log_prod fun i _ ↦ (div_pos (toReal_pos_of_support_eq_univ hQ (x i))
      (toReal_pos_of_support_eq_univ hP (x i))).ne']

/-- For full-support distributions $P$ and $Q$, `llrClassifier P Q x = true` if and only if
$P^{\otimes N}(x) < Q^{\otimes N}(x)$. -/
theorem llrClassifier_eq_true_iff_prodPMF_lt [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) (x : Fin N → X) :
    llrClassifier P Q x = true ↔
      (prodPMF (fun _ : Fin N ↦ P) x).toReal < (prodPMF (fun _ : Fin N ↦ Q) x).toReal := by
  have hPx : 0 < (prodPMF (fun _ : Fin N ↦ P) x).toReal :=
    toReal_pos_of_support_eq_univ (support_prodPMF_eq_univ hP) x
  have hQx : 0 < (prodPMF (fun _ : Fin N ↦ Q) x).toReal :=
    toReal_pos_of_support_eq_univ (support_prodPMF_eq_univ hQ) x
  rw [llrClassifier_eq_true_iff, llrSum_eq_log_div_prodPMF hP hQ,
    Real.log_pos_iff (div_pos hQx hPx).le, one_lt_div hPx]

/-- For full-support distributions $P$ and $Q$, `llrClassifier P Q x = false` if and only if
$Q^{\otimes N}(x) \le P^{\otimes N}(x)$. -/
theorem llrClassifier_eq_false_iff_prodPMF_le [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) (x : Fin N → X) :
    llrClassifier P Q x = false ↔
      (prodPMF (fun _ : Fin N ↦ Q) x).toReal ≤ (prodPMF (fun _ : Fin N ↦ P) x).toReal := by
  rw [← Bool.not_eq_true, llrClassifier_eq_true_iff_prodPMF_lt hP hQ, not_lt]

private lemma toReal_rnDeriv_add_pmf_mul {Z : Type*} {μ₀ μ₁ : PMF Z}
    (z : Z) :
    let _ : MeasurableSpace Z := ⊤
    ((@PMF.toMeasure Z ⊤ μ₀).rnDeriv
        (@PMF.toMeasure Z ⊤ μ₀ + @PMF.toMeasure Z ⊤ μ₁) z).toReal *
      ((μ₀ z).toReal + (μ₁ z).toReal) = (μ₀ z).toReal := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let P₀ : Measure Z := μ₀.toMeasure
  let P₁ : Measure Z := μ₁.toMeasure
  have hwd : (P₀ + P₁).withDensity (P₀.rnDeriv (P₀ + P₁)) = P₀ :=
    Measure.withDensity_rnDeriv_eq P₀ (P₀ + P₁)
      (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have heval : P₀.rnDeriv (P₀ + P₁) z * (P₀ + P₁) {z} = P₀ {z} := by
    have h1 : ((P₀ + P₁).withDensity (P₀.rnDeriv (P₀ + P₁))) {z} = P₀ {z} := by rw [hwd]
    rwa [withDensity_apply (P₀.rnDeriv (P₀ + P₁)) trivial, lintegral_singleton] at h1
  have hsum_apply : (P₀ + P₁) {z} = μ₀ z + μ₁ z := by
    simp [P₀, P₁, PMF.toMeasure_apply_singleton]
  have hp0_apply : P₀ {z} = μ₀ z := PMF.toMeasure_apply_singleton μ₀ z trivial
  have hto := congrArg ENNReal.toReal heval
  rw [ENNReal.toReal_mul, hsum_apply, ENNReal.toReal_add (μ₀.apply_ne_top z) (μ₁.apply_ne_top z),
    hp0_apply] at hto
  exact hto

/-- Identification of the Neyman–Pearson test `ProbabilityTheory.npTest` at threshold $k = 1$ and
tie-breaking weight $\gamma = 0$ with `llrClassifier P Q`. -/
theorem npTest_one_zero_prodPMF_eq_llrClassifier [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    @npTest (Fin N → X) ⊤ (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ P)))
        (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ Q))) 1 0 =
      (rejectRegionQ (llrClassifier (N := N) P Q) : Set (Fin N → X)).indicator 1 := by
  let _ : MeasurableSpace (Fin N → X) := ⊤
  let μ₀ := prodPMF (fun _ : Fin N ↦ P)
  let μ₁ := prodPMF (fun _ : Fin N ↦ Q)
  have hμ₀ : μ₀.support = Set.univ := support_prodPMF_eq_univ hP
  have hμ₁ : μ₁.support = Set.univ := support_prodPMF_eq_univ hQ
  ext x
  have hsum_pos : 0 < (μ₀ x).toReal + (μ₁ x).toReal :=
    add_pos (toReal_pos_of_support_eq_univ hμ₀ x) (toReal_pos_of_support_eq_univ hμ₁ x)
  have hmul₀ := toReal_rnDeriv_add_pmf_mul (μ₀ := μ₀) (μ₁ := μ₁) x
  have hmul₁ := toReal_rnDeriv_add_pmf_mul (μ₀ := μ₁) (μ₁ := μ₀) x
  rw [add_comm (μ₁.toMeasure) (μ₀.toMeasure), add_comm ((μ₁ x).toReal) ((μ₀ x).toReal)] at hmul₁
  have hlt_iff :
      1 * (μ₀.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal <
          (μ₁.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal ↔
        (μ₀ x).toReal < (μ₁ x).toReal := by
    rw [one_mul, ← mul_lt_mul_iff_left₀ hsum_pos, hmul₀, hmul₁]
  rw [npTest_apply]
  by_cases hx : (μ₀ x).toReal < (μ₁ x).toReal
  · have hlt : 1 * (μ₀.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal <
        (μ₁.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal := hlt_iff.mpr hx
    rw [ite_eq_left hlt]
    have hx_mem : x ∈ (rejectRegionQ (llrClassifier (N := N) P Q) : Set (Fin N → X)) := by
      rw [Finset.mem_coe, mem_rejectRegionQ, llrClassifier_eq_true_iff_prodPMF_lt hP hQ]
      exact hx
    rw [Set.indicator_of_mem hx_mem, Pi.one_apply]
  · have hlt : ¬ 1 * (μ₀.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal <
        (μ₁.toMeasure.rnDeriv (μ₀.toMeasure + μ₁.toMeasure) x).toReal := by
      rwa [hlt_iff]
    rw [ite_eq_right hlt]
    have hx_not : x ∉ (rejectRegionQ (llrClassifier (N := N) P Q) : Set (Fin N → X)) := by
      rw [Finset.mem_coe, mem_rejectRegionQ, llrClassifier_eq_true_iff_prodPMF_lt hP hQ]
      exact hx
    rw [Set.indicator_of_notMem hx_not]
    split_ifs <;> rfl

/-- **Neyman–Pearson Lemma** (`main.tex` line 83): among all randomized tests with Type-I error at
most $\alpha(\mathcal{C}_{\mathrm{LLR}})$, `llrClassifier P Q` is most powerful. -/
theorem isMostPowerfulTest_llrClassifier [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    @IsMostPowerfulTest (Fin N → X) ⊤
      (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ P)))
      (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ Q)))
      (typeIError P (llrClassifier (N := N) P Q))
      ((rejectRegionQ (llrClassifier (N := N) P Q) : Set (Fin N → X)).indicator 1) := by
  let _ : MeasurableSpace (Fin N → X) := ⊤
  have hnp := @isMostPowerfulTest_npTest (Fin N → X) ⊤
    (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ P)))
    (@PMF.toMeasure (Fin N → X) ⊤ (prodPMF (fun _ : Fin N ↦ Q)))
    _ _ 1 0 zero_le_one (left_mem_Icc.mpr zero_le_one)
  rw [npTest_one_zero_prodPMF_eq_llrClassifier hP hQ,
    ← typeIError_eq_testPower P (llrClassifier (N := N) P Q)] at hnp
  exact hnp

/-- Exact Bayes error representation for `llrClassifier P Q`:
$p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) =
\frac{1}{2} \sum_{x \in X^N} \min(P^{\otimes N}(x), Q^{\otimes N}(x))$. -/
theorem bayesError_llrClassifier_eq_half_sum_min [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    bayesError P Q (llrClassifier (N := N) P Q) =
      (1 / 2 : ℝ) * ∑ x : Fin N → X,
        min (prodPMF (fun _ : Fin N ↦ P) x).toReal (prodPMF (fun _ : Fin N ↦ Q) x).toReal := by
  rw [bayesError_def, typeIError_def, typeIIError_def, ← mul_add,
    ← sum_rejectRegionQ_add_sum_rejectRegionP (llrClassifier (N := N) P Q)
      (fun x ↦ min (prodPMF (fun _ : Fin N ↦ P) x).toReal
        (prodPMF (fun _ : Fin N ↦ Q) x).toReal)]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
    (Finset.sum_congr rfl fun x hx ↦ ?_)
  · rw [mem_rejectRegionQ, llrClassifier_eq_true_iff_prodPMF_lt hP hQ] at hx
    exact (min_eq_left hx.le).symm
  · rw [mem_rejectRegionP, llrClassifier_eq_false_iff_prodPMF_le hP hQ] at hx
    exact (min_eq_right hx).symm

/-- For full-support distributions $P$ and $Q$ on a finite alphabet $X$, `llrClassifier P Q` is
Bayes-optimal under a uniform prior. -/
theorem isBayesOptimalClassifier_llrClassifier [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    IsBayesOptimalClassifier P Q (llrClassifier (N := N) P Q) := by
  intro C'
  rw [bayesError_llrClassifier_eq_half_sum_min hP hQ]
  exact half_sum_min_le_bayesError P Q C'

/-- For full-support distributions $P$ and $Q$ on a finite alphabet $X$, the Bayes error rate of
`llrClassifier P Q` is at most $\frac{1}{2}$. -/
theorem bayesError_llrClassifier_le_half [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    bayesError P Q (llrClassifier (N := N) P Q) ≤ 1 / 2 := by
  rw [bayesError_llrClassifier_eq_half_sum_min hP hQ]
  have hsum : (∑ x : Fin N → X,
      min (prodPMF (fun _ : Fin N ↦ P) x).toReal
        (prodPMF (fun _ : Fin N ↦ Q) x).toReal) ≤ 1 := by
    rw [← (prodPMF (fun _ : Fin N ↦ P)).sum_toReal_eq_one]
    exact Finset.sum_le_sum fun x _ ↦ min_le_left _ _
  linarith

private lemma min_le_rpow_mul_rpow {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min a b ≤ a ^ γ * b ^ (1 - γ) := by
  have hm : 0 < min a b := lt_min ha hb
  calc min a b
      = (min a b) ^ (γ + (1 - γ)) := by simp
    _ = (min a b) ^ γ * (min a b) ^ (1 - γ) := Real.rpow_add hm γ (1 - γ)
    _ ≤ a ^ γ * b ^ (1 - γ) :=
        mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left a b) hγ0)
          (Real.rpow_le_rpow hm.le (min_le_right a b) (sub_nonneg.mpr hγ1))
          (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg ha.le _)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ) (r : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hg a (Finset.mem_cons_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

/-- For full-support distributions $P, Q : \mathrm{PMF}\,X$ and every $\gamma \in [0, 1]$,
$p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) \le
\exp\bigl(-N \cdot \mathcal{B}_\gamma(P \Vert Q)\bigr)$. -/
theorem bayesError_llrClassifier_le_exp_neg_chernoffDiv [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    bayesError P Q (llrClassifier (N := N) P Q) ≤
      Real.exp (-(N : ℝ) * pmfSkewedBhattacharyyaDiv γ P Q) := by
  rw [bayesError_llrClassifier_eq_half_sum_min hP hQ]
  have hmin_nonneg : 0 ≤ ∑ x : Fin N → X,
      min (prodPMF (fun _ : Fin N ↦ P) x).toReal (prodPMF (fun _ : Fin N ↦ Q) x).toReal :=
    Finset.sum_nonneg fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hprod_eq (x : Fin N → X) :
      (prodPMF (fun _ : Fin N ↦ P) x).toReal ^ γ *
          (prodPMF (fun _ : Fin N ↦ Q) x).toReal ^ (1 - γ) =
        ∏ i : Fin N, ((P (x i)).toReal ^ γ * (Q (x i)).toReal ^ (1 - γ)) := by
    rw [toReal_prodPMF_apply, toReal_prodPMF_apply,
      finset_prod_rpow Finset.univ (fun i ↦ (P (x i)).toReal) γ (fun _ _ ↦ ENNReal.toReal_nonneg),
      finset_prod_rpow Finset.univ (fun i ↦ (Q (x i)).toReal) (1 - γ)
        (fun _ _ ↦ ENNReal.toReal_nonneg),
      Finset.prod_mul_distrib]
  have hS_pos : 0 < pmfSkewedBhattacharyyaCoeff γ P Q :=
    pmfSkewedBhattacharyyaCoeff_pos_of_pos P Q fun y ↦
      pos_iff_ne_zero.mpr ((Q.mem_support_iff y).mp (hQ ▸ Set.mem_univ y))
  calc (1 / 2 : ℝ) * ∑ x : Fin N → X,
          min (prodPMF (fun _ : Fin N ↦ P) x).toReal (prodPMF (fun _ : Fin N ↦ Q) x).toReal
      ≤ ∑ x : Fin N → X,
          min (prodPMF (fun _ : Fin N ↦ P) x).toReal (prodPMF (fun _ : Fin N ↦ Q) x).toReal := by
          linarith
    _ ≤ ∑ x : Fin N → X, ((prodPMF (fun _ : Fin N ↦ P) x).toReal ^ γ *
          (prodPMF (fun _ : Fin N ↦ Q) x).toReal ^ (1 - γ)) :=
        Finset.sum_le_sum fun x _ ↦
          min_le_rpow_mul_rpow (toReal_pos_of_support_eq_univ (support_prodPMF_eq_univ hP) x)
            (toReal_pos_of_support_eq_univ (support_prodPMF_eq_univ hQ) x) hγ.1 hγ.2
    _ = (pmfSkewedBhattacharyyaCoeff γ P Q) ^ N := by
        simp_rw [hprod_eq, pmfSkewedBhattacharyyaCoeff_def]
        exact sum_prod_const N (fun y ↦ (P y).toReal ^ γ * (Q y).toReal ^ (1 - γ))
    _ = Real.exp (-(N : ℝ) * pmfSkewedBhattacharyyaDiv γ P Q) := by
        rw [pmfSkewedBhattacharyyaDiv_def,
          show -(N : ℝ) * -Real.log (pmfSkewedBhattacharyyaCoeff γ P Q) =
            (N : ℝ) * Real.log (pmfSkewedBhattacharyyaCoeff γ P Q) by ring,
          Real.exp_nat_mul, Real.exp_log hS_pos]

/-- **Chernoff bound on the LLR Bayes error rate**:
$p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) \le e^{-N\,C(P, Q)}$. -/
theorem bayesError_llrClassifier_le_exp_neg_chernoffInfo [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    bayesError P Q (llrClassifier (N := N) P Q) ≤
      Real.exp (-(N : ℝ) * chernoffInfo P Q) := by
  obtain ⟨γ, hγ, _, hEq⟩ := exists_isGreatest_pmfSkewedBhattacharyyaDiv hP hQ
  rw [hEq]
  exact bayesError_llrClassifier_le_exp_neg_chernoffDiv hP hQ hγ

/-- **Corollary 1 (`main.tex:209-231`, Eq. `(22)`)**: for full-support distributions
$P, Q : \mathrm{PMF}\,X$,
$p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) \le e^{-N\,D_{\mathrm{JS}}(P, Q)\,\log 2}$. -/
theorem bayesError_llrClassifier_le_exp_neg_jsDiv2 [Fintype X] {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    bayesError P Q (llrClassifier (N := N) P Q) ≤
      Real.exp (-(N : ℝ) * jsDiv2 P Q * Real.log 2) := by
  refine (bayesError_llrClassifier_le_exp_neg_chernoffInfo hP hQ).trans ?_
  rw [Real.exp_le_exp]
  have hle := log_two_mul_jsDiv2_le_chernoffInfo hP hQ
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Equation `(23)` (`main.tex:226-229`): for distinct distributions $P \ne Q$ and
$\epsilon > 0$, $e^{-N\,D_{\mathrm{JS}}(P, Q)\,\log 2} \le \epsilon \iff
N \ge \frac{\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)\,\log 2}$. -/
theorem exp_neg_mul_jsDiv2_le_iff {P Q : PMF X} (hne : P ≠ Q) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Real.exp (-(N : ℝ) * jsDiv2 P Q * Real.log 2) ≤ ε ↔
      Real.log (1 / ε) / (jsDiv2 P Q * Real.log 2) ≤ (N : ℝ) := by
  have hd : 0 < jsDiv2 P Q := (jsDiv2_pos_iff P Q).mpr hne
  have hdlog : 0 < jsDiv2 P Q * Real.log 2 := mul_pos hd (Real.log_pos one_lt_two)
  rw [← Real.le_log_iff_exp_le hε, one_div, Real.log_inv, div_le_iff₀ hdlog]
  constructor <;> intro h <;> linarith

/-- **Theorem 1 (`main.tex:87-94`, Eq. `(7)`)**: for distinct full-support
distributions $P \ne Q$ on a finite alphabet $X$ and any target error rate $\epsilon > 0$, whenever
$N \ge \frac{\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)\,\log 2}$, the Bayes probability of error of
`llrClassifier P Q` satisfies $p_e^{(N)} \le \epsilon$. (Here $P \ne Q$ makes the paper's positive
denominator $d = D_{\mathrm{JS}}(P, Q)$ explicit.) -/
theorem bayesError_llrClassifier_le_of_sample_complexity [Fintype X] {P Q : PMF X} {ε : ℝ}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) (hne : P ≠ Q) (hε : 0 < ε)
    (hN : Real.log (1 / ε) / (jsDiv2 P Q * Real.log 2) ≤ (N : ℝ)) :
    bayesError P Q (llrClassifier (N := N) P Q) ≤ ε :=
  (bayesError_llrClassifier_le_exp_neg_jsDiv2 hP hQ).trans
    ((exp_neg_mul_jsDiv2_le_iff hne hε N).mpr hN)

end LlrClassifier

/-! ### Single-sample classification and Lin's Bayes error bound -/

section SingleSampleClassifier

variable {X : Type*}

/-- The single-sample log-likelihood-ratio classifier
$\mathcal{C}_{\mathrm{single}}(x) = \mathbb{1}\bigl[\log \frac{Q(x)}{P(x)} > 0\bigr]$. -/
noncomputable def singleLlrClassifier (P Q : PMF X) (x : X) : Bool :=
  decide (0 < Real.log ((Q x).toReal / (P x).toReal))

/-- Unfolding formula for `singleLlrClassifier`. -/
theorem singleLlrClassifier_def (P Q : PMF X) :
    singleLlrClassifier P Q = fun x ↦ decide (0 < Real.log ((Q x).toReal / (P x).toReal)) := by
  rfl

variable [Fintype X]

/-- The single-sample Type-I error probability $\alpha(c) = \sum_{x : c(x) = \mathrm{true}} P(x)$
of a local decision rule $c : X \to \mathrm{Bool}$. -/
noncomputable def singleTypeIError (P : PMF X) (c : X → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ c x = true), (P x).toReal

/-- Unfolding formula for `singleTypeIError`. -/
theorem singleTypeIError_def (P : PMF X) (c : X → Bool) :
    singleTypeIError P c = ∑ x ∈ Finset.univ.filter (fun x ↦ c x = true), (P x).toReal := by
  rfl

/-- Nonnegativity of `singleTypeIError`. -/
theorem singleTypeIError_nonneg (P : PMF X) (c : X → Bool) :
    0 ≤ singleTypeIError P c :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `singleTypeIError P c ≤ 1`. -/
theorem singleTypeIError_le_one (P : PMF X) (c : X → Bool) :
    singleTypeIError P c ≤ 1 := by
  rw [singleTypeIError_def, ← P.sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Membership of `singleTypeIError P c` in $[0, 1]$. -/
theorem singleTypeIError_mem_Icc (P : PMF X) (c : X → Bool) :
    singleTypeIError P c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨singleTypeIError_nonneg P c, singleTypeIError_le_one P c⟩

/-- The single-sample Type-II error probability $\beta(c) = \sum_{x : c(x) = \mathrm{false}} Q(x)$
of a local decision rule $c : X \to \mathrm{Bool}$. -/
noncomputable def singleTypeIIError (Q : PMF X) (c : X → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ c x = false), (Q x).toReal

/-- Unfolding formula for `singleTypeIIError`. -/
theorem singleTypeIIError_def (Q : PMF X) (c : X → Bool) :
    singleTypeIIError Q c = ∑ x ∈ Finset.univ.filter (fun x ↦ c x = false), (Q x).toReal := by
  rfl

/-- Nonnegativity of `singleTypeIIError`. -/
theorem singleTypeIIError_nonneg (Q : PMF X) (c : X → Bool) :
    0 ≤ singleTypeIIError Q c :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `singleTypeIIError Q c ≤ 1`. -/
theorem singleTypeIIError_le_one (Q : PMF X) (c : X → Bool) :
    singleTypeIIError Q c ≤ 1 := by
  rw [singleTypeIIError_def, ← Q.sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Membership of `singleTypeIIError Q c` in $[0, 1]$. -/
theorem singleTypeIIError_mem_Icc (Q : PMF X) (c : X → Bool) :
    singleTypeIIError Q c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨singleTypeIIError_nonneg Q c, singleTypeIIError_le_one Q c⟩

/-- The single-sample uniform-prior Bayes error probability
$p_e(c) = \frac{1}{2}\alpha(c) + \frac{1}{2}\beta(c)$. -/
noncomputable def singleBayesError (P Q : PMF X) (c : X → Bool) : ℝ :=
  (1 / 2 : ℝ) * singleTypeIError P c + (1 / 2 : ℝ) * singleTypeIIError Q c

/-- Unfolding formula for `singleBayesError`. -/
theorem singleBayesError_def (P Q : PMF X) (c : X → Bool) :
    singleBayesError P Q c =
      (1 / 2 : ℝ) * singleTypeIError P c + (1 / 2 : ℝ) * singleTypeIIError Q c := by
  rfl

/-- Nonnegativity of `singleBayesError`. -/
theorem singleBayesError_nonneg (P Q : PMF X) (c : X → Bool) :
    0 ≤ singleBayesError P Q c :=
  add_nonneg (mul_nonneg (by norm_num) (singleTypeIError_nonneg P c))
    (mul_nonneg (by norm_num) (singleTypeIIError_nonneg Q c))

/-- Upper bound `singleBayesError P Q c ≤ 1`. -/
theorem singleBayesError_le_one (P Q : PMF X) (c : X → Bool) :
    singleBayesError P Q c ≤ 1 := by
  rw [singleBayesError_def]
  linarith [singleTypeIError_le_one P c, singleTypeIIError_le_one Q c]

/-- Membership of `singleBayesError P Q c` in $[0, 1]$. -/
theorem singleBayesError_mem_Icc (P Q : PMF X) (c : X → Bool) :
    singleBayesError P Q c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨singleBayesError_nonneg P Q c, singleBayesError_le_one P Q c⟩

private lemma sum_filter_true_add_false (c : X → Bool) (f : X → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ c x = true), f x) +
        (∑ x ∈ Finset.univ.filter (fun x ↦ c x = false), f x) =
      ∑ x : X, f x := by
  have heq : Finset.univ.filter (fun x ↦ c x = false) =
      Finset.univ.filter (fun x ↦ ¬ (c x = true)) := by
    ext x; simp
  rw [heq, Finset.sum_filter_add_sum_filter_not]

/-- Lower bound on the single-sample Bayes error of any local classifier $c : X \to \mathrm{Bool}$:
$\frac{1}{2} \sum_{x \in X} \min(P(x), Q(x)) \le p_e(c)$. -/
theorem half_sum_min_le_singleBayesError (P Q : PMF X) (c : X → Bool) :
    (1 / 2 : ℝ) * (∑ x : X, min (P x).toReal (Q x).toReal) ≤ singleBayesError P Q c := by
  rw [singleBayesError_def, singleTypeIError_def, singleTypeIIError_def, ← mul_add,
    ← sum_filter_true_add_false c (fun x ↦ min (P x).toReal (Q x).toReal)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact Finset.sum_le_sum fun x _ ↦ min_le_left _ _
  · exact Finset.sum_le_sum fun x _ ↦ min_le_right _ _

/-- A single-sample classifier $c : X \to \mathrm{Bool}$ is Bayes-optimal for $P$ and $Q$ under a
uniform prior if it minimizes `singleBayesError P Q` over all classifiers
$c' : X \to \mathrm{Bool}$. -/
def IsBayesOptimalSingleClassifier (P Q : PMF X) (c : X → Bool) : Prop :=
  ∀ c' : X → Bool, singleBayesError P Q c ≤ singleBayesError P Q c'

/-- Unfolding formula for `IsBayesOptimalSingleClassifier`. -/
theorem isBayesOptimalSingleClassifier_def (P Q : PMF X) (c : X → Bool) :
    IsBayesOptimalSingleClassifier P Q c =
      (∀ c' : X → Bool, singleBayesError P Q c ≤ singleBayesError P Q c') := by
  rfl

/-- Characterization of `IsBayesOptimalSingleClassifier`. -/
@[simp, grind =]
theorem isBayesOptimalSingleClassifier_iff {P Q : PMF X} {c : X → Bool} :
    IsBayesOptimalSingleClassifier P Q c ↔
      ∀ c' : X → Bool, singleBayesError P Q c ≤ singleBayesError P Q c' :=
  Iff.rfl

/-- For full-support distributions $P, Q : \mathrm{PMF}\,X$, the single-sample Bayes error of
`singleLlrClassifier P Q` equals $\frac{1}{2} \sum_{x \in X} \min(P(x), Q(x))$. -/
theorem singleBayesError_singleLlrClassifier_eq_half_sum_min {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    singleBayesError P Q (singleLlrClassifier P Q) =
      (1 / 2 : ℝ) * ∑ x : X, min (P x).toReal (Q x).toReal := by
  rw [singleBayesError_def, singleTypeIError_def, singleTypeIIError_def, ← mul_add,
    ← sum_filter_true_add_false (singleLlrClassifier P Q)
      (fun x ↦ min (P x).toReal (Q x).toReal)]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
    (Finset.sum_congr rfl fun x hx ↦ ?_)
  · have hPx := toReal_pos_of_support_eq_univ hP x
    have hQx := toReal_pos_of_support_eq_univ hQ x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleLlrClassifier_def,
      decide_eq_true_iff, Real.log_pos_iff (div_pos hQx hPx).le, one_lt_div hPx] at hx
    exact (min_eq_left hx.le).symm
  · have hPx := toReal_pos_of_support_eq_univ hP x
    have hQx := toReal_pos_of_support_eq_univ hQ x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleLlrClassifier_def,
      decide_eq_false_iff_not, not_lt, Real.log_le_iff_le_exp (div_pos hQx hPx), Real.exp_zero,
      div_le_one hPx] at hx
    exact (min_eq_right hx).symm

/-- For full-support distributions $P, Q : \mathrm{PMF}\,X$, `singleLlrClassifier P Q` is a
Bayes-optimal single-sample classifier. -/
theorem isBayesOptimalSingleClassifier_singleLlrClassifier {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    IsBayesOptimalSingleClassifier P Q (singleLlrClassifier P Q) := by
  intro c'
  rw [singleBayesError_singleLlrClassifier_eq_half_sum_min hP hQ]
  exact half_sum_min_le_singleBayesError P Q c'

/-- Every Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$ achieves the minimum
Bayes error $\frac{1}{2} \sum_{x \in X} \min(P(x), Q(x))$. -/
theorem singleBayesError_eq_half_sum_min_of_isBayesOptimalSingleClassifier {P Q : PMF X}
    {c : X → Bool} (hc : IsBayesOptimalSingleClassifier P Q c) :
    singleBayesError P Q c = (1 / 2 : ℝ) * ∑ x : X, min (P x).toReal (Q x).toReal := by
  let c₀ : X → Bool := fun x ↦ decide ((P x).toReal < (Q x).toReal)
  have hc₀ : singleBayesError P Q c₀ = (1 / 2 : ℝ) * ∑ x : X, min (P x).toReal (Q x).toReal := by
    rw [singleBayesError_def, singleTypeIError_def, singleTypeIIError_def, ← mul_add,
      ← sum_filter_true_add_false c₀ (fun x ↦ min (P x).toReal (Q x).toReal)]
    congr 1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
      (Finset.sum_congr rfl fun x hx ↦ ?_)
    · simp only [c₀, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff] at hx
      exact (min_eq_left hx.le).symm
    · simp only [c₀, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        not_lt] at hx
      exact (min_eq_right hx).symm
  exact le_antisymm ((hc c₀).trans_eq hc₀) (half_sum_min_le_singleBayesError P Q c)

/-- **Lin's single-sample Bayes error bound**: for any
$P, Q : \mathrm{PMF}\,X$ and any Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$,
$p_e(c) \le \frac{1}{2}\bigl(1 - D_{\mathrm{JS}}(P, Q)\bigr)$. -/
theorem singleBayesError_le_half_one_sub_jsDiv2 {P Q : PMF X} {c : X → Bool}
    (hc : IsBayesOptimalSingleClassifier P Q c) :
    singleBayesError P Q c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q) := by
  rw [singleBayesError_eq_half_sum_min_of_isBayesOptimalSingleClassifier hc]
  have hmin_eq (a b : ℝ) : min a b = (1 / 2 : ℝ) * (a + b - |a - b|) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_min : (∑ x : X, min (P x).toReal (Q x).toReal) = 1 - (1 / 2 : ℝ) * tvDistPMF P Q := by
    simp_rw [hmin_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      P.sum_toReal_eq_one, Q.sum_toReal_eq_one, tvDistPMF_def]
    ring
  rw [hsum_min]
  linarith [jsDiv2_le_half_tvDistPMF P Q]

/-- Every Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$ has Bayes error rate
$p_e(c) \le \frac{1}{2}$. -/
theorem singleBayesError_le_half_of_isBayesOptimalSingleClassifier {P Q : PMF X} {c : X → Bool}
    (hc : IsBayesOptimalSingleClassifier P Q c) :
    singleBayesError P Q c ≤ 1 / 2 := by
  have hlin := singleBayesError_le_half_one_sub_jsDiv2 hc
  have hjs := jsDiv2_nonneg P Q
  linarith

end SingleSampleClassifier

end Papers.arxiv_2607_06270
