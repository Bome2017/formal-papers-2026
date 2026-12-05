module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Avital, Aryeh Kontorovich, George
   Salafatinos, "TV over Bernoulli products: the small parameter regime", arXiv:2602.21828 (v1),
   https://arxiv.org/abs/2602.21828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Slice Decomposition and Total Variation Bounds for Bernoulli Products in the Tiny Regime

This module formalizes the Hamming-slice discrepancy decomposition and the $\ell_1$ equivalence of
total variation distance between $n$-fold inhomogeneous Bernoulli product measures in the tiny
parameter regime $p_i, q_i \le 1 / n^2$, in Lean with standard axioms.

For parameter profiles $p, q : \mathrm{Fin}\,n \to [0, 1]$, we connect the product Bernoulli
probability measure `ProbabilityTheory.bernoulliProdMeasure`, the normalized total variation
distance `ProbabilityTheory.probTvDist`, and the Poisson–binomial subset weight
`TauCeti.Probability.poissonBinomialWeight` to explicit Hamming-slice discrepancies
$\Delta_k(p, q)$, establish the classic global $\ell_1$ upper bound
$\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \|p - q\|_1$, and prove the sharp two-sided
$\ell_1$ bounds
\[
  \frac{1}{4}\,\|p - q\|_1 \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \|p - q\|_1
\]
whenever $p_i, q_i \le 1 / n^2$ for all $i \in \mathrm{Fin}\,n$ ($n \ge 1$).

## Main declarations

* `Papers.arxiv_2602_21828.atomConfig`, `Papers.arxiv_2602_21828.atomConfigEquiv`:
  indicator configuration $\omega_S : \mathrm{Fin}\,n \to \mathrm{Bool}$ of $S \subseteq [n]$ and
  equivalence $\mathrm{Finset}(\mathrm{Fin}\,n) \simeq (\mathrm{Fin}\,n \to \mathrm{Bool})$.
* `Papers.arxiv_2602_21828.atomMass`: product Bernoulli atom mass
  $P_S(y) = (\prod_{i \in S} y_i) \prod_{i \notin S} (1 - y_i)$, with singleton/measure bridges and
  odds/erase factorizations (`atomMass_eq_empty_mul_prod_odds`, `atomMass_eq_odds_mul_erase`,
  `atomMass_div_one_sub_of_notMem`).
* `Papers.arxiv_2602_21828.leaveOneOutZeroMass`: leave-one-out zero-atom factor
  $P_{-i}(y) = \prod_{j \ne i} (1 - y_j)$ and singleton factorization `atomMass_singleton`.
* `Papers.arxiv_2602_21828.atomDiscrepancy`, `Papers.arxiv_2602_21828.sliceDiscrepancy`:
  signed atom discrepancy $\delta_S(p, q) = P_S(p) - P_S(q)$, Hamming $k$-slice discrepancy
  $\Delta_k(p, q)$, and slice decomposition
  `two_mul_probTvDist_bernoulliProdMeasure_eq_sum_sliceDiscrepancy`.
* `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_le_l1`,
  `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_le_sum_abs`:
  global $\ell_1$ upper bound on $[0, 1]^n$.
* `Papers.arxiv_2602_21828.three_quarters_le_leaveOneOutZeroMass`,
  `Papers.arxiv_2602_21828.abs_leaveOneOutZeroMass_sub_le`,
  `Papers.arxiv_2602_21828.half_sum_abs_le_sliceDiscrepancy_one_of_tiny`:
  leave-one-out lower bound, $\ell_1$-Lipschitz bound, and singleton-slice lower bound in the tiny
  regime.
* `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_tiny_bounds`,
  `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_tiny_bounds_sum`,
  `Papers.arxiv_2602_21828.exists_tiny_regime_nontrivial_witness`:
  two-sided $\ell_1$ characterization of $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))$ on
  $[0, 1 / n^2]^n$ and concrete $n = 3$ intended-domain witness.

## Source correspondence

In `arxiv.tex`:
* `\label{sec:setup}` and `\eqref{eq:PS_def}`: `atomConfig`, `atomConfigEquiv`, `atomMass`,
  `atomMass_empty`, `bernoulliProdMeasure_real_singleton_atomConfig`,
  `coe_poissonBinomialWeight_eq_atomMass`, `sum_atomMass`, `atomMass_eq_empty_mul_prod_odds`,
  `atomMass_eq_odds_mul_erase`, `atomMass_div_one_sub_of_notMem`.
* `\label{def:slice_discrepancies}` and `\eqref{eq:tv-delta}`: `atomDiscrepancy`,
  `sliceDiscrepancy`, `sliceDiscrepancy_zero`, `sliceDiscrepancy_one`,
  `sliceDiscrepancy_one_eq_sum`, `sliceDiscrepancy_two_eq_sum_lt`,
  `two_mul_probTvDist_bernoulliProdMeasure_eq_sum_sliceDiscrepancy`,
  `probTvDist_bernoulliProdMeasure_eq_half_sum_sliceDiscrepancy`,
  `half_sliceDiscrepancy_le_probTvDist_bernoulliProdMeasure`.
* `\label{sec:tiny}`, and
  `\label{thm:intro_tiny_tv}`: `leaveOneOutZeroMass`, `atomMass_singleton`,
  `probTvDist_bernoulliProdMeasure_le_l1`, `probTvDist_bernoulliProdMeasure_le_sum_abs`,
  `three_quarters_le_leaveOneOutZeroMass`, `abs_leaveOneOutZeroMass_sub_le`,
  `half_sum_abs_le_sliceDiscrepancy_one_of_tiny`,
  `probTvDist_bernoulliProdMeasure_tiny_bounds`,
  `probTvDist_bernoulliProdMeasure_tiny_bounds_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21828

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators

/-! ### Product Bernoulli atom configurations and masses -/

/-- Boolean indicator configuration $\omega_S : \mathrm{Fin}\,n \to \mathrm{Bool}$ with open
coordinates (`true`) precisely on $S \subseteq \mathrm{Fin}\,n$. -/
def atomConfig {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

/-- Definitional expansion of `atomConfig`. -/
theorem atomConfig_def {n : ℕ} (S : Finset (Fin n)) :
    atomConfig S = fun i ↦ decide (i ∈ S) := by rfl

/-- Coordinate evaluation of `atomConfig S` at $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem atomConfig_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    atomConfig S i = decide (i ∈ S) := by rfl

/-- Canonical bijection between subsets $S \subseteq \mathrm{Fin}\,n$ and Boolean configurations
$\omega : \mathrm{Fin}\,n \to \mathrm{Bool}$ matching $S$ with its indicator `atomConfig S`. -/
def atomConfigEquiv {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := atomConfig
  invFun ω := Finset.univ.filter (fun i ↦ ω i = true)
  left_inv S := by
    ext i
    simp [atomConfig]
  right_inv ω := by
    ext i
    simp [atomConfig]

/-- Forward application of `atomConfigEquiv` is `atomConfig`. -/
@[simp, grind =]
theorem atomConfigEquiv_apply {n : ℕ} (S : Finset (Fin n)) :
    atomConfigEquiv S = atomConfig S := by rfl

/-- Inverse application of `atomConfigEquiv` extracts the `Finset` of `true` coordinates. -/
@[simp, grind =]
theorem atomConfigEquiv_symm_apply {n : ℕ} (ω : Fin n → Bool) :
    atomConfigEquiv.symm ω = Finset.univ.filter (fun i ↦ ω i = true) := by rfl

/-- Product Bernoulli mass $P_S(y) = (\prod_{i \in S} y_i) \prod_{i \notin S} (1 - y_i)$ assigned
by parameter profile $y : \mathrm{Fin}\,n \to [0, 1]$ to the atom with ones in $S$. -/
noncomputable def atomMass {n : ℕ} (y : Fin n → unitInterval) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, (y i : ℝ)) * ∏ i ∈ Sᶜ, (1 - (y i : ℝ))

/-- Definitional expansion of `atomMass`. -/
theorem atomMass_def {n : ℕ} (y : Fin n → unitInterval) (S : Finset (Fin n)) :
    atomMass y S = (∏ i ∈ S, (y i : ℝ)) * ∏ i ∈ Sᶜ, (1 - (y i : ℝ)) := by rfl

/-- Every product Bernoulli atom mass $P_S(y)$ is nonnegative. -/
theorem atomMass_nonneg {n : ℕ} (y : Fin n → unitInterval) (S : Finset (Fin n)) :
    0 ≤ atomMass y S := by
  rw [atomMass_def]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (y i).2.1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (y i).2.2)

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hag)

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (finset_prod_le_prod s hf0 hf1).trans_eq Finset.prod_const_one

/-- Every product Bernoulli atom mass $P_S(y)$ is at most $1$. -/
theorem atomMass_le_one {n : ℕ} (y : Fin n → unitInterval) (S : Finset (Fin n)) :
    atomMass y S ≤ 1 := by
  rw [atomMass_def]
  have h1 := finset_prod_le_one S (fun i _ ↦ (y i).2.1) fun i _ ↦ (y i).2.2
  have h2 : 0 ≤ ∏ i ∈ Sᶜ, (1 - (y i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (y i).2.2
  have h3 := finset_prod_le_one Sᶜ (fun i _ ↦ sub_nonneg.mpr (y i).2.2)
    fun i _ ↦ sub_le_self 1 (y i).2.1
  nlinarith

/-- The all-zeros atom mass $P_\emptyset(y)$ equals $\prod_{i = 1}^n (1 - y_i)$. -/
@[simp]
theorem atomMass_empty {n : ℕ} (y : Fin n → unitInterval) :
    atomMass y ∅ = ∏ i : Fin n, (1 - (y i : ℝ)) := by
  simp [atomMass_def]

/-- Real singleton probability of `atomConfig S` under `bernoulliProdMeasure y` equals
`atomMass y S`. -/
theorem bernoulliProdMeasure_real_singleton_atomConfig {n : ℕ} (y : Fin n → unitInterval)
    (S : Finset (Fin n)) :
    (bernoulliProdMeasure y).real {atomConfig S} = atomMass y S := by
  rw [bernoulliProdMeasure_real_singleton, atomMass_def, ← Finset.prod_mul_prod_compl S]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]

/-- Real singleton probability of any Boolean configuration $\omega : \mathrm{Fin}\,n \to
\mathrm{Bool}$ under `bernoulliProdMeasure y` equals `atomMass y` at its set of open coordinates. -/
theorem bernoulliProdMeasure_real_singleton_eq_atomMass {n : ℕ} (y : Fin n → unitInterval)
    (ω : Fin n → Bool) :
    (bernoulliProdMeasure y).real {ω} =
      atomMass y (Finset.univ.filter fun i ↦ ω i = true) := by
  conv_lhs => rw [← atomConfigEquiv.apply_symm_apply ω]
  exact bernoulliProdMeasure_real_singleton_atomConfig y (atomConfigEquiv.symm ω)

/-- Coercing `TauCeti.Probability.poissonBinomialWeight y S` from `ℝ≥0` to `ℝ` recovers
`atomMass y S`. -/
theorem coe_poissonBinomialWeight_eq_atomMass {n : ℕ} (y : Fin n → unitInterval)
    (S : Finset (Fin n)) :
    (TauCeti.Probability.poissonBinomialWeight y S : ℝ) = atomMass y S := by
  simp [TauCeti.Probability.poissonBinomialWeight_def, atomMass_def]

/-- The product Bernoulli atom masses $P_S(y)$ sum to $1$ over all $S \subseteq \mathrm{Fin}\,n$. -/
theorem sum_atomMass {n : ℕ} (y : Fin n → unitInterval) :
    ∑ S : Finset (Fin n), atomMass y S = 1 := by
  simp_rw [← coe_poissonBinomialWeight_eq_atomMass]
  exact_mod_cast TauCeti.Probability.sum_poissonBinomialWeight y

/-- Odds-coordinate factorization $P_S(y) = P_\emptyset(y) \prod_{i \in S} \frac{y_i}{1 - y_i}$
whenever $y_i < 1$ for all $i \in S$. -/
theorem atomMass_eq_empty_mul_prod_odds {n : ℕ} {y : Fin n → unitInterval} {S : Finset (Fin n)}
    (hy : ∀ i ∈ S, (y i : ℝ) < 1) :
    atomMass y S = atomMass y ∅ * ∏ i ∈ S, ((y i : ℝ) / (1 - (y i : ℝ))) := by
  have hne : ∏ i ∈ S, (1 - (y i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hy i hi).ne'
  rw [atomMass_empty, ← Finset.prod_mul_prod_compl S, Finset.prod_div_distrib, atomMass_def]
  field_simp [hne]

/-- Single-element odds recursion $P_S(y) = \frac{y_i}{1 - y_i} P_{S \setminus \{i\}}(y)$ for
$i \in S$ with $y_i < 1$. -/
theorem atomMass_eq_odds_mul_erase {n : ℕ} {y : Fin n → unitInterval} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (hy : (y i : ℝ) < 1) :
    atomMass y S = ((y i : ℝ) / (1 - (y i : ℝ))) * atomMass y (S.erase i) := by
  have hne : 1 - (y i : ℝ) ≠ 0 := sub_ne_zero.mpr hy.ne'
  have hi_compl : i ∈ (S.erase i)ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase i S)
  have herase_compl : (S.erase i)ᶜ.erase i = Sᶜ := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · simp [hji]
  rw [atomMass_def, atomMass_def, ← Finset.mul_prod_erase S _ hi,
    ← Finset.mul_prod_erase (S.erase i)ᶜ _ hi_compl, herase_compl]
  field_simp [hne]

/-- Canceling the $(1 - y_i)$ factor from $P_T(y)$ when $i \notin T$ and $y_i < 1$ yields the
restricted product Bernoulli mass over $\mathrm{Fin}\,n \setminus \{i\}$. -/
theorem atomMass_div_one_sub_of_notMem {n : ℕ} {y : Fin n → unitInterval} {T : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ T) (hy : (y i : ℝ) < 1) :
    atomMass y T / (1 - (y i : ℝ)) =
      (∏ j ∈ T, (y j : ℝ)) * ∏ l ∈ (Finset.univ.erase i) \ T, (1 - (y l : ℝ)) := by
  have hne : 1 - (y i : ℝ) ≠ 0 := sub_ne_zero.mpr hy.ne'
  have hi_compl : i ∈ Tᶜ := Finset.mem_compl.mpr hi
  have herase : Tᶜ.erase i = (Finset.univ.erase i) \ T := by
    ext l
    simp [and_comm]
  rw [atomMass_def, ← Finset.mul_prod_erase Tᶜ _ hi_compl, herase]
  field_simp [hne]

/-! ### Leave-one-out zero mass -/

/-- Leave-one-out zero-atom product $P_{-i}(y) = \prod_{j \ne i} (1 - y_j)$ over
$\mathrm{Fin}\,n \setminus \{i\}$. -/
noncomputable def leaveOneOutZeroMass {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (1 - (y j : ℝ))

/-- Definitional expansion of `leaveOneOutZeroMass`. -/
theorem leaveOneOutZeroMass_def {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    leaveOneOutZeroMass y i = ∏ j ∈ Finset.univ.erase i, (1 - (y j : ℝ)) := by rfl

/-- Nonnegativity $0 \le P_{-i}(y)$ of the leave-one-out zero-atom product. -/
theorem leaveOneOutZeroMass_nonneg {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    0 ≤ leaveOneOutZeroMass y i :=
  Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (y j).2.2

/-- Upper bound $P_{-i}(y) \le 1$ on the leave-one-out zero-atom product. -/
theorem leaveOneOutZeroMass_le_one {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    leaveOneOutZeroMass y i ≤ 1 := by
  rw [leaveOneOutZeroMass_def]
  exact finset_prod_le_one _ (fun j _ ↦ sub_nonneg.mpr (y j).2.2)
    fun j _ ↦ sub_le_self 1 (y j).2.1

/-- Singleton atom mass factorization $P_{\{i\}}(y) = y_i P_{-i}(y)$. -/
@[simp]
theorem atomMass_singleton {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    atomMass y {i} = (y i : ℝ) * leaveOneOutZeroMass y i := by
  rw [atomMass_def, leaveOneOutZeroMass_def, Finset.prod_singleton]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-! ### Slice discrepancies and total variation slice decomposition -/

/-- Signed atom discrepancy $\delta_S(p, q) = P_S(p) - P_S(q)$ at subset
$S \subseteq \mathrm{Fin}\,n$. -/
noncomputable def atomDiscrepancy {n : ℕ} (p q : Fin n → unitInterval) (S : Finset (Fin n)) : ℝ :=
  atomMass p S - atomMass q S

/-- Definitional expansion of `atomDiscrepancy`. -/
theorem atomDiscrepancy_def {n : ℕ} (p q : Fin n → unitInterval) (S : Finset (Fin n)) :
    atomDiscrepancy p q S = atomMass p S - atomMass q S := by rfl

/-- The signed atom discrepancy $\delta_S(p, p)$ of identical profiles vanishes. -/
@[simp]
theorem atomDiscrepancy_self {n : ℕ} (p : Fin n → unitInterval) (S : Finset (Fin n)) :
    atomDiscrepancy p p S = 0 := sub_self _

/-- Swapping parameter profiles negates the signed atom discrepancy:
$\delta_S(q, p) = -\delta_S(p, q)$. -/
theorem atomDiscrepancy_swap {n : ℕ} (p q : Fin n → unitInterval) (S : Finset (Fin n)) :
    atomDiscrepancy q p S = -atomDiscrepancy p q S := by
  rw [atomDiscrepancy_def, atomDiscrepancy_def, neg_sub]

/-- Absolute atom discrepancy $|\delta_S(p, q)|$ is symmetric in $p$ and $q$. -/
theorem abs_atomDiscrepancy_comm {n : ℕ} (p q : Fin n → unitInterval) (S : Finset (Fin n)) :
    |atomDiscrepancy p q S| = |atomDiscrepancy q p S| := by
  rw [atomDiscrepancy_swap, abs_neg]

/-- Absolute Hamming $k$-slice discrepancy
$\Delta_k(p, q) = \sum_{S \subseteq \mathrm{Fin}\,n,\,|S| = k} |\delta_S(p, q)|$. -/
noncomputable def sliceDiscrepancy {n : ℕ} (p q : Fin n → unitInterval) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, |atomDiscrepancy p q S|

/-- Definitional expansion of `sliceDiscrepancy`. -/
theorem sliceDiscrepancy_def {n : ℕ} (p q : Fin n → unitInterval) (k : ℕ) :
    sliceDiscrepancy p q k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, |atomDiscrepancy p q S| := by rfl

/-- Every Hamming slice discrepancy $\Delta_k(p, q)$ is nonnegative. -/
theorem sliceDiscrepancy_nonneg {n : ℕ} (p q : Fin n → unitInterval) (k : ℕ) :
    0 ≤ sliceDiscrepancy p q k :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every Hamming slice discrepancy $\Delta_k(p, p)$ of identical profiles vanishes. -/
@[simp]
theorem sliceDiscrepancy_self {n : ℕ} (p : Fin n → unitInterval) (k : ℕ) :
    sliceDiscrepancy p p k = 0 := by
  simp [sliceDiscrepancy_def]

/-- Slice discrepancy $\Delta_k(p, q)$ is symmetric in $p$ and $q$. -/
theorem sliceDiscrepancy_comm {n : ℕ} (p q : Fin n → unitInterval) (k : ℕ) :
    sliceDiscrepancy p q k = sliceDiscrepancy q p k := by
  simp_rw [sliceDiscrepancy_def, abs_atomDiscrepancy_comm]

/-- Above the dimension $n$, the Hamming $k$-slice is empty so $\Delta_k(p, q) = 0$. -/
theorem sliceDiscrepancy_of_gt {n : ℕ} (p q : Fin n → unitInterval) {k : ℕ} (hk : n < k) :
    sliceDiscrepancy p q k = 0 := by
  rw [sliceDiscrepancy_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk),
    Finset.sum_empty]

/-- The $0$-slice discrepancy equals $|\delta_\emptyset(p, q)| = |P_\emptyset(p) -
P_\emptyset(q)|$. -/
@[simp]
theorem sliceDiscrepancy_zero {n : ℕ} (p q : Fin n → unitInterval) :
    sliceDiscrepancy p q 0 = |atomDiscrepancy p q ∅| := by
  simp [sliceDiscrepancy_def]

/-- The $1$-slice discrepancy sums $|\delta_{\{i\}}(p, q)|$ over all $i \in \mathrm{Fin}\,n$. -/
theorem sliceDiscrepancy_one {n : ℕ} (p q : Fin n → unitInterval) :
    sliceDiscrepancy p q 1 = ∑ i : Fin n, |atomDiscrepancy p q {i}| := by
  rw [sliceDiscrepancy_def, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-- Explicit product expansion of the singleton-slice discrepancy
$\Delta_1(p, q) = \sum_{i = 1}^n |p_i \prod_{j \ne i} (1 - p_j) - q_i \prod_{j \ne i} (1 -
q_j)|$. -/
theorem sliceDiscrepancy_one_eq_sum {n : ℕ} (p q : Fin n → unitInterval) :
    sliceDiscrepancy p q 1 =
      ∑ i : Fin n, |(p i : ℝ) * (∏ j ∈ Finset.univ.erase i, (1 - (p j : ℝ))) -
        (q i : ℝ) * ∏ j ∈ Finset.univ.erase i, (1 - (q j : ℝ))| := by
  rw [sliceDiscrepancy_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [atomDiscrepancy_def, atomMass_singleton, atomMass_singleton,
    leaveOneOutZeroMass_def, leaveOneOutZeroMass_def]

/-- Ordered-pair sum representation of the doubleton-slice discrepancy
$\Delta_2(p, q) = \sum_{a < b} |\delta_{\{a, b\}}(p, q)|$. -/
theorem sliceDiscrepancy_two_eq_sum_lt {n : ℕ} (p q : Fin n → unitInterval) :
    sliceDiscrepancy p q 2 =
      ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ x.1 < x.2),
        |atomDiscrepancy p q {x.1, x.2}| := by
  rw [sliceDiscrepancy_def]
  symm
  refine Finset.sum_bij (fun x _ ↦ ({x.1, x.2} : Finset (Fin n))) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro x hx
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
  · intro x hx y hy hxy
    have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2
    have hx1 : x.1 ∈ ({y.1, y.2} : Finset (Fin n)) := hxy ▸ by simp
    have hx2 : x.2 ∈ ({y.1, y.2} : Finset (Fin n)) := hxy ▸ by simp
    rcases Finset.mem_insert.mp hx1 with h1 | h1
    · rcases Finset.mem_insert.mp hx2 with h2 | h2
      · exact False.elim ((hxlt.trans_eq (h2.trans h1.symm)).false)
      · exact Prod.ext h1 (Finset.mem_singleton.mp h2)
    · have hx1_eq : x.1 = y.2 := Finset.mem_singleton.mp h1
      rcases Finset.mem_insert.mp hx2 with h2 | h2
      · exact False.elim ((hxlt.trans (h2.trans_lt hylt)).ne hx1_eq)
      · exact False.elim (hxlt.ne (hx1_eq.trans (Finset.mem_singleton.mp h2).symm))
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm b a⟩

/-- Hamming slice decomposition of total variation distance:
$2\,\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) = \sum_{k = 0}^n \Delta_k(p, q)$. -/
theorem two_mul_probTvDist_bernoulliProdMeasure_eq_sum_sliceDiscrepancy {n : ℕ}
    (p q : Fin n → unitInterval) :
    2 * probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
      ∑ k ∈ Finset.range (n + 1), sliceDiscrepancy p q k := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs]
  have hmul : 2 * ((1 / 2 : ℝ) * ∑ ω : Fin n → Bool,
        |(bernoulliProdMeasure p).real {ω} - (bernoulliProdMeasure q).real {ω}|) =
      ∑ ω : Fin n → Bool,
        |(bernoulliProdMeasure p).real {ω} - (bernoulliProdMeasure q).real {ω}| := by ring
  rw [hmul, ← Equiv.sum_comp atomConfigEquiv]
  simp_rw [atomConfigEquiv_apply, bernoulliProdMeasure_real_singleton_atomConfig,
    ← atomDiscrepancy_def]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      S.card ∈ Finset.range (n + 1) := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin n)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sliceDiscrepancy_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [Finset.mem_powersetCard]

/-- Normalized Hamming slice decomposition:
$\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) = \frac{1}{2} \sum_{k = 0}^n \Delta_k(p, q)$. -/
theorem probTvDist_bernoulliProdMeasure_eq_half_sum_sliceDiscrepancy {n : ℕ}
    (p q : Fin n → unitInterval) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), sliceDiscrepancy p q k := by
  linarith [two_mul_probTvDist_bernoulliProdMeasure_eq_sum_sliceDiscrepancy p q]

/-- Every individual Hamming slice discrepancy $\frac{1}{2} \Delta_k(p, q)$ lower-bounds
$\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))$. -/
theorem half_sliceDiscrepancy_le_probTvDist_bernoulliProdMeasure {n : ℕ}
    (p q : Fin n → unitInterval) (k : ℕ) :
    (1 / 2 : ℝ) * sliceDiscrepancy p q k ≤
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  by_cases hk : k ≤ n
  · rw [probTvDist_bernoulliProdMeasure_eq_half_sum_sliceDiscrepancy]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun m _ ↦ sliceDiscrepancy_nonneg p q m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (by norm_num)
  · rw [sliceDiscrepancy_of_gt p q (Nat.lt_of_not_ge hk), mul_zero]
    exact probTvDist_nonneg _ _

/-! ### Global $\ell_1$ upper bound on $[0, 1]^n$ -/

private lemma probTvDist_bernoulliMeasure_eq_abs (r s : unitInterval) :
    probTvDist (bernoulliMeasure true false r) (bernoulliMeasure true false s) =
      |(r : ℝ) - (s : ℝ)| := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_bool]
  have htrue (u : unitInterval) : (bernoulliMeasure true false u).real {true} = (u : ℝ) := by
    rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem u
      (measurableSet_singleton true) rfl (by simp)]
    simp
  have hfalse (u : unitInterval) :
      (bernoulliMeasure true false u).real {false} = 1 - (u : ℝ) := by
    rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem u
      (measurableSet_singleton false) (by simp) rfl]
    simp
  rw [htrue r, htrue s, hfalse r, hfalse s]
  have hsub : (1 - (r : ℝ)) - (1 - (s : ℝ)) = -((r : ℝ) - (s : ℝ)) := by ring
  rw [hsub, abs_neg]
  ring

/-- Coordinate-sum expansion of the canonical $\ell_1$ distance
$\|p - q\|_1 = \sum_{i = 1}^n |p_i - q_i|$ between parameter profiles $p, q : \mathrm{Fin}\,n \to
[0, 1]$. -/
theorem norm_toLp_one_sub_eq_sum_abs {n : ℕ} (p q : Fin n → unitInterval) :
    ‖WithLp.toLp 1 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 1 (fun i : Fin n ↦ (q i : ℝ))‖ =
      ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

/-- Coordinatewise sum upper bound $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le
\sum_{i = 1}^n |p_i - q_i|$ valid for all parameter profiles $p, q \in [0, 1]^n$. -/
theorem probTvDist_bernoulliProdMeasure_le_sum_abs {n : ℕ} (p q : Fin n → unitInterval) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
      ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
  rw [bernoulliProdMeasure_eq_pi, bernoulliProdMeasure_eq_pi]
  refine (InformationTheory.probTvDist_pi_le_sum _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ probTvDist_bernoulliMeasure_eq_abs (p i) (q i)

/-- Canonical $\ell_1$-norm upper bound $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le
\|p - q\|_1$ valid for all parameter profiles $p, q \in [0, 1]^n$. -/
theorem probTvDist_bernoulliProdMeasure_le_l1 {n : ℕ} (p q : Fin n → unitInterval) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
      ‖WithLp.toLp 1 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 1 (fun i : Fin n ↦ (q i : ℝ))‖ := by
  rw [norm_toLp_one_sub_eq_sum_abs]
  exact probTvDist_bernoulliProdMeasure_le_sum_abs p q

/-! ### Tiny parameter regime: $[0, 1 / n^2]^n$ -/

private lemma one_sub_mul_le_one_sub_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_one_sub_pow ht0 ht1 m
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - (m : ℝ) * t) * (1 - t) ≤ (1 - t) ^ m * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg t)]

private lemma nat_sub_one_div_sq_le_quarter {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by norm_num)]
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

/-- In the tiny regime $p_j \le 1 / n^2$ ($n \ge 1$), every leave-one-out zero-atom product
satisfies $P_{-i}(p) = \prod_{j \ne i} (1 - p_j) \ge 3 / 4$. -/
theorem three_quarters_le_leaveOneOutZeroMass {n : ℕ} (hn : 1 ≤ n)
    {p : Fin n → unitInterval} (hp : ∀ j : Fin n, (p j : ℝ) ≤ 1 / (n : ℝ) ^ 2) (i : Fin n) :
    (3 / 4 : ℝ) ≤ leaveOneOutZeroMass p i := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ht0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have ht1 : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hprod : (1 - 1 / (n : ℝ) ^ 2) ^ (n - 1) ≤ leaveOneOutZeroMass p i := by
    rw [leaveOneOutZeroMass_def]
    have hcard : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    exact finset_prod_le_prod _ (fun _ _ ↦ sub_nonneg.mpr ht1)
      fun j _ ↦ sub_le_sub_left (hp j) 1
  have hbern := one_sub_mul_le_one_sub_pow ht0 ht1 (n - 1)
  rw [Nat.cast_sub hn, Nat.cast_one] at hbern
  have hq := nat_sub_one_div_sq_le_quarter hn
  have hdiv : ((n : ℝ) - 1) * (1 / (n : ℝ) ^ 2) = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := mul_one_div _ _
  linarith

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu0 : ∀ j ∈ s, 0 ≤ u j) (hu1 : ∀ j ∈ s, u j ≤ 1)
    (hv0 : ∀ j ∈ s, 0 ≤ v j) (hv1 : ∀ j ∈ s, v j ≤ 1) :
    |(∏ j ∈ s, u j) - ∏ j ∈ s, v j| ≤ ∑ j ∈ s, |u j - v j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks]
    have hsplit : u k * (∏ j ∈ s, u j) - v k * (∏ j ∈ s, v j) =
        (u k - v k) * (∏ j ∈ s, u j) + v k * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) := by ring
    have hpu0 : 0 ≤ ∏ j ∈ s, u j :=
      Finset.prod_nonneg fun j hj ↦ hu0 j (Finset.mem_insert_of_mem hj)
    have hpu1 : ∏ j ∈ s, u j ≤ 1 :=
      finset_prod_le_one s (fun j hj ↦ hu0 j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hu1 j (Finset.mem_insert_of_mem hj)
    have hvk0 : 0 ≤ v k := hv0 k (Finset.mem_insert_self k s)
    have hvk1 : v k ≤ 1 := hv1 k (Finset.mem_insert_self k s)
    have hih := ih (fun j hj ↦ hu0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hu1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hv0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hv1 j (Finset.mem_insert_of_mem hj))
    calc |u k * (∏ j ∈ s, u j) - v k * (∏ j ∈ s, v j)|
        ≤ |(u k - v k) * (∏ j ∈ s, u j)| + |v k * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j)| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ = |u k - v k| * (∏ j ∈ s, u j) + v k * |(∏ j ∈ s, u j) - ∏ j ∈ s, v j| := by
          rw [abs_mul, abs_of_nonneg hpu0, abs_mul, abs_of_nonneg hvk0]
      _ ≤ |u k - v k| * 1 + 1 * ∑ j ∈ s, |u j - v j| := by
          gcongr
      _ = |u k - v k| + ∑ j ∈ s, |u j - v j| := by ring

/-- Coordinatewise $\ell_1$-Lipschitz bound $|P_{-i}(p) - P_{-i}(q)| \le \sum_{k \ne i} |p_k -
q_k|$ for leave-one-out zero-atom products. -/
theorem abs_leaveOneOutZeroMass_sub_le {n : ℕ} (p q : Fin n → unitInterval) (i : Fin n) :
    |leaveOneOutZeroMass p i - leaveOneOutZeroMass q i| ≤
      ∑ k ∈ Finset.univ.erase i, |(p k : ℝ) - (q k : ℝ)| := by
  rw [leaveOneOutZeroMass_def, leaveOneOutZeroMass_def]
  refine (abs_prod_sub_prod_le (Finset.univ.erase i) (fun k ↦ 1 - (p k : ℝ))
    (fun k ↦ 1 - (q k : ℝ))
    (fun k _ ↦ sub_nonneg.mpr (p k).2.2) (fun k _ ↦ sub_le_self 1 (p k).2.1)
    (fun k _ ↦ sub_nonneg.mpr (q k).2.2) (fun k _ ↦ sub_le_self 1 (q k).2.1)).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : (1 - (p k : ℝ)) - (1 - (q k : ℝ)) = -((p k : ℝ) - (q k : ℝ)) := by ring
  rw [hsub, abs_neg]

/-- In the tiny regime $p_i, q_i \le 1 / n^2$ ($n \ge 1$), the singleton-slice discrepancy controls
half the $\ell_1$ parameter distance: $\frac{1}{2} \sum_{i = 1}^n |p_i - q_i| \le
\Delta_1(p, q)$. -/
theorem half_sum_abs_le_sliceDiscrepancy_one_of_tiny {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ 1 / (n : ℝ) ^ 2) :
    (1 / 2 : ℝ) * ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| ≤ sliceDiscrepancy p q 1 := by
  have hpt (i : Fin n) :
      (3 / 4 : ℝ) * |(p i : ℝ) - (q i : ℝ)| -
          (q i : ℝ) * (∑ k ∈ Finset.univ.erase i, |(p k : ℝ) - (q k : ℝ)|) ≤
        |atomDiscrepancy p q {i}| := by
    have hsplit : atomDiscrepancy p q {i} =
        ((p i : ℝ) - (q i : ℝ)) * leaveOneOutZeroMass p i +
          (q i : ℝ) * (leaveOneOutZeroMass p i - leaveOneOutZeroMass q i) := by
      rw [atomDiscrepancy_def, atomMass_singleton, atomMass_singleton]
      ring
    have hrev : |((p i : ℝ) - (q i : ℝ)) * leaveOneOutZeroMass p i| -
          |(q i : ℝ) * (leaveOneOutZeroMass p i - leaveOneOutZeroMass q i)| ≤
        |atomDiscrepancy p q {i}| := by
      have htri := abs_add_le (atomDiscrepancy p q {i})
        (-((q i : ℝ) * (leaveOneOutZeroMass p i - leaveOneOutZeroMass q i)))
      have hcancel : atomDiscrepancy p q {i} +
          -((q i : ℝ) * (leaveOneOutZeroMass p i - leaveOneOutZeroMass q i)) =
          ((p i : ℝ) - (q i : ℝ)) * leaveOneOutZeroMass p i := by
        rw [hsplit]
        ring
      rw [hcancel, abs_neg] at htri
      linarith
    rw [abs_mul, abs_of_nonneg (leaveOneOutZeroMass_nonneg p i), abs_mul,
      abs_of_nonneg (q i).2.1] at hrev
    have hlb := mul_le_mul_of_nonneg_left (three_quarters_le_leaveOneOutZeroMass hn hp i)
      (abs_nonneg ((p i : ℝ) - (q i : ℝ)))
    have hub := mul_le_mul_of_nonneg_left (abs_leaveOneOutZeroMass_sub_le p q i) (q i).2.1
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hpt i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← sliceDiscrepancy_one] at hsum
  have hswap : ∑ i : Fin n, (q i : ℝ) * (∑ k ∈ Finset.univ.erase i, |(p k : ℝ) - (q k : ℝ)|) =
      ∑ k : Fin n, |(p k : ℝ) - (q k : ℝ)| * ∑ i ∈ Finset.univ.erase k, (q i : ℝ) := by
    calc ∑ i : Fin n, (q i : ℝ) * (∑ k ∈ Finset.univ.erase i, |(p k : ℝ) - (q k : ℝ)|)
        = ∑ i : Fin n, ∑ k : Fin n,
            if k ≠ i then (q i : ℝ) * |(p k : ℝ) - (q k : ℝ)| else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp
      _ = ∑ k : Fin n, ∑ i : Fin n,
            if k ≠ i then (q i : ℝ) * |(p k : ℝ) - (q k : ℝ)| else 0 := Finset.sum_comm
      _ = ∑ k : Fin n, |(p k : ℝ) - (q k : ℝ)| * ∑ i ∈ Finset.univ.erase k, (q i : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun i _ ↦ mul_comm _ (q i : ℝ)
          ext i
          simp [ne_comm]
  have hq_sum (k : Fin n) : ∑ i ∈ Finset.univ.erase k, (q i : ℝ) ≤ 1 / 4 := by
    have hcard : ((Finset.univ : Finset (Fin n)).erase k).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    calc ∑ i ∈ Finset.univ.erase k, (q i : ℝ)
        ≤ ∑ _i ∈ Finset.univ.erase k, (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hq i
      _ = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, mul_one_div]
      _ ≤ 1 / 4 := nat_sub_one_div_sq_le_quarter hn
  have hdouble_le :
      ∑ k : Fin n, |(p k : ℝ) - (q k : ℝ)| * (∑ i ∈ Finset.univ.erase k, (q i : ℝ)) ≤
        (1 / 4 : ℝ) * ∑ k : Fin n, |(p k : ℝ) - (q k : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc |(p k : ℝ) - (q k : ℝ)| * (∑ i ∈ Finset.univ.erase k, (q i : ℝ))
        ≤ |(p k : ℝ) - (q k : ℝ)| * (1 / 4) :=
          mul_le_mul_of_nonneg_left (hq_sum k) (abs_nonneg _)
      _ = (1 / 4 : ℝ) * |(p k : ℝ) - (q k : ℝ)| := mul_comm _ _
  rw [hswap] at hsum
  linarith

/-- Two-sided coordinate-sum $\ell_1$ bounds for Bernoulli product total variation in the tiny
regime $p_i, q_i \le 1 / n^2$ ($n \ge 1$):
$\frac{1}{4} \sum_{i = 1}^n |p_i - q_i| \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le
\sum_{i = 1}^n |p_i - q_i|$. -/
theorem probTvDist_bernoulliProdMeasure_tiny_bounds_sum {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ 1 / (n : ℝ) ^ 2) :
    (1 / 4 : ℝ) * ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| ≤
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
  refine ⟨?_, probTvDist_bernoulliProdMeasure_le_sum_abs p q⟩
  have h1 := half_sum_abs_le_sliceDiscrepancy_one_of_tiny hn hp hq
  have h2 := half_sliceDiscrepancy_le_probTvDist_bernoulliProdMeasure p q 1
  linarith

/-- Two-sided $\ell_1$-norm characterization of Bernoulli product total variation in the tiny
regime $p, q \in [0, 1 / n^2]^n$ ($n \ge 1$):
$\frac{1}{4}\,\|p - q\|_1 \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \|p - q\|_1$. -/
theorem probTvDist_bernoulliProdMeasure_tiny_bounds {n : ℕ} (hn : 1 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ 1 / (n : ℝ) ^ 2) :
    (1 / 4 : ℝ) *
          ‖WithLp.toLp 1 (fun i : Fin n ↦ (p i : ℝ)) -
            WithLp.toLp 1 (fun i : Fin n ↦ (q i : ℝ))‖ ≤
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        ‖WithLp.toLp 1 (fun i : Fin n ↦ (p i : ℝ)) -
          WithLp.toLp 1 (fun i : Fin n ↦ (q i : ℝ))‖ := by
  rw [norm_toLp_one_sub_eq_sum_abs]
  exact probTvDist_bernoulliProdMeasure_tiny_bounds_sum hn hp hq

/-! ### Non-vacuity witness in the tiny regime -/

/-- Concrete $n = 3$ witness $p, q : \mathrm{Fin}\,3 \to [0, 1]$ with distinct strictly positive
coordinates in $(0, 1 / 9]$ satisfying the tiny-regime hypothesis $p_i, q_i \le 1 / 3^2$,
$p \ne q$, and $0 < \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))$. -/
theorem exists_tiny_regime_nontrivial_witness :
    ∃ p q : Fin 3 → unitInterval,
      Function.Injective p ∧
      (∀ i : Fin 3, 0 < (p i : ℝ)) ∧
      (∀ i : Fin 3, 0 < (q i : ℝ)) ∧
      (∀ i : Fin 3, (p i : ℝ) ≤ 1 / (3 : ℝ) ^ 2) ∧
      (∀ i : Fin 3, (q i : ℝ) ≤ 1 / (3 : ℝ) ^ 2) ∧
      p ≠ q ∧
      0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  let p : Fin 3 → unitInterval :=
    ![⟨1 / 9, by norm_num⟩, ⟨1 / 18, by norm_num⟩, ⟨1 / 27, by norm_num⟩]
  let q : Fin 3 → unitInterval :=
    ![⟨1 / 18, by norm_num⟩, ⟨1 / 27, by norm_num⟩, ⟨1 / 36, by norm_num⟩]
  have hp_pos : ∀ i : Fin 3, 0 < (p i : ℝ) := by
    intro i; fin_cases i <;> norm_num [p]
  have hq_pos : ∀ i : Fin 3, 0 < (q i : ℝ) := by
    intro i; fin_cases i <;> norm_num [q]
  have hp_tiny : ∀ i : Fin 3, (p i : ℝ) ≤ 1 / (3 : ℝ) ^ 2 := by
    intro i; fin_cases i <;> norm_num [p]
  have hq_tiny : ∀ i : Fin 3, (q i : ℝ) ≤ 1 / (3 : ℝ) ^ 2 := by
    intro i; fin_cases i <;> norm_num [q]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hval : (p i : ℝ) = (p j : ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hpq_ne : p ≠ q := by
    intro heq
    have h0 : (p 0 : ℝ) = (q 0 : ℝ) := congrArg (fun f : Fin 3 → unitInterval ↦ (f 0 : ℝ)) heq
    norm_num [p, q] at h0
  refine ⟨p, q, hp_inj, hp_pos, hq_pos, hp_tiny, hq_tiny, hpq_ne, ?_⟩
  have hlb := (probTvDist_bernoulliProdMeasure_tiny_bounds_sum (by decide) hp_tiny hq_tiny).1
  have hsum_pos : 0 < (1 / 4 : ℝ) * ∑ i : Fin 3, |(p i : ℝ) - (q i : ℝ)| := by
    rw [Fin.sum_univ_three]
    norm_num [p, q]
  exact hsum_pos.trans_le hlb

end Papers.arxiv_2602_21828
