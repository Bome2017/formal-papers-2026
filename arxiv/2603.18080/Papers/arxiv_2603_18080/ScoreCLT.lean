module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Dichotomy
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.InfinitePi

/-!
# Standardized Canonical Score Laws, Berry–Esseen Bounds, and Central Limit Theorems

This module formalizes the standardized canonical likelihood-ratio score representations,
Berry–Esseen bounds, and central limit theorems under both the null and single-user-changed
alternative shuffled laws in Section 6 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle
Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`), under standard Lean axioms:

1. **Score statistics and discrete shuffle probability measures**:
   - Centered canonical likelihood ratio $U_{n,d}(N) = L_{n,d}^{ab}(N) - 1$
     (`canonicalCenteredLR`), standardized score
     $S_{n,d}(N) = U_{n,d}(N) / \sqrt{I_{0,d}(a, b) / n}$ (`canonicalStdScore`), and
     log-likelihood ratio $\Lambda_{n,d}(N) = \log L_{n,d}^{ab}(N)$ (`canonicalLogLR`).
   - Tuple and histogram probability measures `nullTupleMeasure`, `altTupleMeasureAt`,
     `nullHistMeasure`, and `altHistMeasure`.
2. **Null Berry–Esseen bound and null central limit theorem**:
   - Third absolute moment bound $\mathbb{E}|Z_{i,d}|^3 \le (\lambda - 1) I_d$, null
     Berry–Esseen inequality
     (`kolmogorovDistToStdNormal_canonicalStdScore_null_le`), and null
     central limit theorem (`tendstoInDistribution_canonicalStdScore_null`).
3. **Alternative score decomposition, scale perturbation, and alternative CLT**:
   - Distinguished-user expectation $\mathbb{E}_Q[Z_{*,d}] = I_d$
     (`integral_pairwiseLR_sub_one_altTupleMeasureAt`), exact shifted
     decomposition $S_{n,d} - \sqrt{I_d / n} = c_n A_{n,d} + B_{n,d}$ for $n \ge 2$
     (`canonicalStdScore_sub_canonicalGaussianScale_tupleToHist`),
     Gaussian scale-perturbation estimate $\sup_t |\Phi(t / c_n) - \Phi(t)| \le 1 / (n - 1)$
     (`abs_stdNormalCdf_div_sqrt_sub_le`), alternative Kolmogorov
     bound (`kolmogorovDistToStdNormal_canonicalStdScore_sub_alt_le`),
     and alternative central limit theorem (`tendstoInDistribution_canonicalStdScore_sub_alt`).

## Main declarations

- `Papers.arxiv_2603_18080.canonicalCenteredLR`,
  `Papers.arxiv_2603_18080.canonicalStdScore`,
  `Papers.arxiv_2603_18080.canonicalLogLR`
- `Papers.arxiv_2603_18080.nullTupleMeasure`,
  `Papers.arxiv_2603_18080.altTupleMeasureAt`,
  `Papers.arxiv_2603_18080.nullHistMeasure`,
  `Papers.arxiv_2603_18080.altHistMeasure`
- `Papers.arxiv_2603_18080.kolmogorovDistToStdNormal_canonicalStdScore_null_le`,
  `Papers.arxiv_2603_18080.tendstoInDistribution_canonicalStdScore_null`
- `Papers.arxiv_2603_18080.integral_pairwiseLR_sub_one_altTupleMeasureAt`,
  `Papers.arxiv_2603_18080.canonicalStdScore_sub_canonicalGaussianScale_tupleToHist`,
  `Papers.arxiv_2603_18080.abs_stdNormalCdf_div_sqrt_sub_le`,
  `Papers.arxiv_2603_18080.kolmogorovDistToStdNormal_canonicalStdScore_sub_alt_le`,
  `Papers.arxiv_2603_18080.tendstoInDistribution_canonicalStdScore_sub_alt`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Canonical Score Statistics and Discrete Shuffle Probability Measures -/

section ScoreDefs

variable {X Y : Type*}

/-- The centered canonical likelihood ratio
$U_{n,d}^{ab}(N) := L_{n,d}^{ab}(N) - 1 = \frac{1}{n} \sum_{y \in Y} N_y (w_{ab,d}(y) - 1)$. -/
noncomputable def canonicalCenteredLR [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) : ℝ :=
  canonicalLR W a b N - 1

/-- Unfolding formula for `canonicalCenteredLR`. -/
lemma canonicalCenteredLR_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    canonicalCenteredLR W a b N = canonicalLR W a b N - 1 :=
  rfl

/-- Evaluation of `canonicalCenteredLR` on a tuple histogram `tupleToHist y` for $n \ge 1$. -/
theorem canonicalCenteredLR_tupleToHist [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Y) :
    canonicalCenteredLR W a b (tupleToHist y) =
      (1 / (n : ℝ)) * ∑ i : Fin n, (pairwiseLR W a b (y i) - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [canonicalCenteredLR_def, canonicalLR_tupleToHist, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- The standardized canonical likelihood-ratio score
$S_{n,d}^{ab}(N) := U_{n,d}^{ab}(N) / \sqrt{I_{0,d}(a, b) / n}$
(Equation `\label{eq:null-clt}`). -/
noncomputable def canonicalStdScore [Fintype Y] (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (N : ValidHist (Y := Y) n) : ℝ :=
  canonicalCenteredLR W a b N / canonicalGaussianScale W n a b

/-- Unfolding formula for `canonicalStdScore`. -/
lemma canonicalStdScore_def [Fintype Y] (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (N : ValidHist (Y := Y) n) :
    canonicalStdScore W a b n N = canonicalCenteredLR W a b N / canonicalGaussianScale W n a b :=
  rfl

/-- The canonical log-likelihood ratio $\Lambda_{n,d}^{ab}(N) := \log L_{n,d}^{ab}(N)$
(Equation `\label{eq:LAN-null}`). -/
noncomputable def canonicalLogLR [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) : ℝ :=
  Real.log (canonicalLR W a b N)

/-- Unfolding formula for `canonicalLogLR`. -/
lemma canonicalLogLR_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    canonicalLogLR W a b N = Real.log (canonicalLR W a b N) :=
  rfl

/-- The null $n$-tuple probability measure on `(Finset.univ : Finset (Fin n → Y))` (with the
discrete $\sigma$-algebra `⊤`) induced by `nullTupleDist W a n`. -/
noncomputable def nullTupleMeasure [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    @Measure (Finset.univ : Finset (Fin n → Y)) ⊤ :=
  finsetWeightMeasure (Finset.univ : Finset (Fin n → Y)) (nullTupleDist W a n)
    (fun y _ ↦ (isProbDist_nullTupleDist hW a n).nonneg y)
    (isProbDist_nullTupleDist hW a n).sum_eq_one

/-- Unfolding formula for `nullTupleMeasure`. -/
lemma nullTupleMeasure_def [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    nullTupleMeasure hW a n =
      finsetWeightMeasure (Finset.univ : Finset (Fin n → Y)) (nullTupleDist W a n)
        (fun y _ ↦ (isProbDist_nullTupleDist hW a n).nonneg y)
        (isProbDist_nullTupleDist hW a n).sum_eq_one :=
  rfl

/-- `nullTupleMeasure` is a probability measure. -/
lemma isProbabilityMeasure_nullTupleMeasure [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    @IsProbabilityMeasure (Finset.univ : Finset (Fin n → Y)) ⊤ (nullTupleMeasure hW a n) :=
  instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _

/-- The alternative $n$-tuple probability measure on `(Finset.univ : Finset (Fin n → Y))` (with
the discrete $\sigma$-algebra `⊤`) induced by `altTupleDistAt W a b i₀`. -/
noncomputable def altTupleMeasureAt [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    @Measure (Finset.univ : Finset (Fin n → Y)) ⊤ :=
  finsetWeightMeasure (Finset.univ : Finset (Fin n → Y)) (altTupleDistAt W a b i₀)
    (fun y _ ↦ (isProbDist_altTupleDistAt hW a b i₀).nonneg y)
    (isProbDist_altTupleDistAt hW a b i₀).sum_eq_one

/-- Unfolding formula for `altTupleMeasureAt`. -/
lemma altTupleMeasureAt_def [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    altTupleMeasureAt hW a b i₀ =
      finsetWeightMeasure (Finset.univ : Finset (Fin n → Y)) (altTupleDistAt W a b i₀)
        (fun y _ ↦ (isProbDist_altTupleDistAt hW a b i₀).nonneg y)
        (isProbDist_altTupleDistAt hW a b i₀).sum_eq_one :=
  rfl

/-- `altTupleMeasureAt` is a probability measure. -/
lemma isProbabilityMeasure_altTupleMeasureAt [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    @IsProbabilityMeasure (Finset.univ : Finset (Fin n → Y)) ⊤ (altTupleMeasureAt hW a b i₀) :=
  instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _

/-- The null shuffled histogram probability measure $P_{n,d}^{ab}$ on
`(Finset.univ : Finset (ValidHist (Y := Y) n))` (with the discrete $\sigma$-algebra `⊤`). -/
noncomputable def nullHistMeasure [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    @Measure (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤ :=
  finsetWeightMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) (nullHistDist W a n)
    (fun N _ ↦ (isProbDist_nullHistDist hW a n).nonneg N)
    (isProbDist_nullHistDist hW a n).sum_eq_one

/-- Unfolding formula for `nullHistMeasure`. -/
lemma nullHistMeasure_def [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    nullHistMeasure hW a n =
      finsetWeightMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) (nullHistDist W a n)
        (fun N _ ↦ (isProbDist_nullHistDist hW a n).nonneg N)
        (isProbDist_nullHistDist hW a n).sum_eq_one :=
  rfl

/-- `nullHistMeasure` is a probability measure. -/
lemma isProbabilityMeasure_nullHistMeasure [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    @IsProbabilityMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
      (nullHistMeasure hW a n) :=
  instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _

/-- The alternative shuffled histogram probability measure $Q_{n,d}^{ab}$ on
`(Finset.univ : Finset (ValidHist (Y := Y) n))` (with the discrete $\sigma$-algebra `⊤`). -/
noncomputable def altHistMeasure [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    @Measure (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤ :=
  finsetWeightMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) (altHistDist W a b i₀)
    (fun N _ ↦ (isProbDist_altHistDist hW a b i₀).nonneg N)
    (isProbDist_altHistDist hW a b i₀).sum_eq_one

/-- Unfolding formula for `altHistMeasure`. -/
lemma altHistMeasure_def [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    altHistMeasure hW a b i₀ =
      finsetWeightMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) (altHistDist W a b i₀)
        (fun N _ ↦ (isProbDist_altHistDist hW a b i₀).nonneg N)
        (isProbDist_altHistDist hW a b i₀).sum_eq_one :=
  rfl

/-- `altHistMeasure` is a probability measure. -/
lemma isProbabilityMeasure_altHistMeasure [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    @IsProbabilityMeasure (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
      (altHistMeasure hW a b i₀) :=
  instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _

end ScoreDefs

/-! ### Null and Alternative Berry–Esseen Bounds and Central Limit Theorems -/

section ScoreCLT

variable {X Y : Type*}

private lemma nonempty_output_of_isLDP_score {W : X → Y → ℝ} [Nonempty X] [Fintype Y]
    {ε₀ : ℝ} (hW : IsLDP W ε₀) : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hsum := hW.isDiscreteMarkovKernel.sum_eq_one x
  simp at hsum

private lemma nullHistMeasure_real_setOf [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) (P : ValidHist (Y := Y) n → Prop) :
    (nullHistMeasure hW a n).real {N : (Finset.univ : Finset (ValidHist (Y := Y) n)) | P N.1} =
      (nullTupleMeasure hW a n).real
        {y : (Finset.univ : Finset (Fin n → Y)) | P (tupleToHist y.1)} := by
  have h1 := finsetWeightMeasure_real_setOf (Finset.univ : Finset (ValidHist (Y := Y) n))
    (nullHistDist W a n) (fun N _ ↦ (isProbDist_nullHistDist hW a n).nonneg N)
    (isProbDist_nullHistDist hW a n).sum_eq_one P
  have h2 := finsetWeightMeasure_real_setOf (Finset.univ : Finset (Fin n → Y))
    (nullTupleDist W a n) (fun y _ ↦ (isProbDist_nullTupleDist hW a n).nonneg y)
    (isProbDist_nullTupleDist hW a n).sum_eq_one (fun y ↦ P (tupleToHist y))
  rw [nullHistMeasure_def, nullTupleMeasure_def, h1, h2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  by_cases hPN : P N
  · rw [Set.indicator_of_mem hPN, nullHistDist_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyP : y ∈ {j | P (tupleToHist j)} := by
      rw [Set.mem_ofPred_eq, (Finset.mem_filter.mp hy).2]
      exact hPN
    rw [Set.indicator_of_mem hyP]
  · rw [Set.indicator_of_notMem hPN]
    refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
    have hyP : y ∉ {j | P (tupleToHist j)} := by
      rw [Set.mem_ofPred_eq, (Finset.mem_filter.mp hy).2]
      exact hPN
    rw [Set.indicator_of_notMem hyP]

private lemma altHistMeasure_real_setOf [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n)
    (P : ValidHist (Y := Y) n → Prop) :
    (altHistMeasure hW a b i₀).real {N : (Finset.univ : Finset (ValidHist (Y := Y) n)) | P N.1} =
      (altTupleMeasureAt hW a b i₀).real
        {y : (Finset.univ : Finset (Fin n → Y)) | P (tupleToHist y.1)} := by
  have h1 := finsetWeightMeasure_real_setOf (Finset.univ : Finset (ValidHist (Y := Y) n))
    (altHistDist W a b i₀) (fun N _ ↦ (isProbDist_altHistDist hW a b i₀).nonneg N)
    (isProbDist_altHistDist hW a b i₀).sum_eq_one P
  have h2 := finsetWeightMeasure_real_setOf (Finset.univ : Finset (Fin n → Y))
    (altTupleDistAt W a b i₀) (fun y _ ↦ (isProbDist_altTupleDistAt hW a b i₀).nonneg y)
    (isProbDist_altTupleDistAt hW a b i₀).sum_eq_one (fun y ↦ P (tupleToHist y))
  rw [altHistMeasure_def, altTupleMeasureAt_def, h1, h2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  by_cases hPN : P N
  · rw [Set.indicator_of_mem hPN, altHistDist_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyP : y ∈ {j | P (tupleToHist j)} := by
      rw [Set.mem_ofPred_eq, (Finset.mem_filter.mp hy).2]
      exact hPN
    rw [Set.indicator_of_mem hyP]
  · rw [Set.indicator_of_notMem hPN]
    refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
    have hyP : y ∉ {j | P (tupleToHist j)} := by
      rw [Set.mem_ofPred_eq, (Finset.mem_filter.mp hy).2]
      exact hPN
    rw [Set.indicator_of_notMem hyP]

private lemma abs_pairwiseLR_sub_one_le_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) (y : Y) :
    |pairwiseLR W a b y - 1| ≤ Real.exp ε₀ - 1 := by
  have hmem := pairwiseLR_mem_Icc_of_isLDP hW hpos a b y
  have hε₀ : 0 ≤ ε₀ := by
    have : Nonempty X := ⟨a⟩
    have : Nonempty Y := nonempty_output_of_isLDP_score hW
    exact nonneg_of_isLDP hW hpos
  have hlam : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hinv_ge : 2 - Real.exp ε₀ ≤ Real.exp (-ε₀) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos ε₀)]
    nlinarith [sq_nonneg (Real.exp ε₀ - 1)]
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma integral_abs_pairwiseLR_sub_one_cube_le [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    ∫ r, |r - 1| ^ 3 ∂(lrPushforwardMeasure W hW.isDiscreteMarkovKernel a b) ≤
      (Real.exp ε₀ - 1) * pairwiseChiSq W a b := by
  rw [integral_lrPushforwardMeasure W hW.isDiscreteMarkovKernel a b (by fun_prop),
    pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hbound := abs_pairwiseLR_sub_one_le_of_isLDP hW hpos a b y
  have hcube : |pairwiseLR W a b y - 1| ^ 3 ≤
      (Real.exp ε₀ - 1) * (pairwiseLR W a b y - 1) ^ 2 := by
    calc
      |pairwiseLR W a b y - 1| ^ 3 =
          |pairwiseLR W a b y - 1| * |pairwiseLR W a b y - 1| ^ 2 := by ring
      _ ≤ (Real.exp ε₀ - 1) * |pairwiseLR W a b y - 1| ^ 2 :=
          mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ = (Real.exp ε₀ - 1) * (pairwiseLR W a b y - 1) ^ 2 := by rw [sq_abs]
  calc
    W a y * |pairwiseLR W a b y - 1| ^ 3
        ≤ W a y * ((Real.exp ε₀ - 1) * (pairwiseLR W a b y - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hcube (hW.isDiscreteMarkovKernel.nonneg a y)
    _ = (Real.exp ε₀ - 1) * (W a y * (pairwiseLR W a b y - 1) ^ 2) := by ring

private noncomputable def centeredLRMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) : Measure ℝ :=
  (lrPushforwardMeasure W hW a b).map (fun r : ℝ ↦ r - 1)

private lemma centeredLRMeasure_def [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) :
    centeredLRMeasure W hW a b = (lrPushforwardMeasure W hW a b).map (fun r : ℝ ↦ r - 1) :=
  rfl

private lemma isProbabilityMeasure_centeredLRMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) :
    IsProbabilityMeasure (centeredLRMeasure W hW a b) := by
  refine ⟨?_⟩
  rw [centeredLRMeasure_def,
    Measure.map_apply (f := fun r : ℝ ↦ r - 1) (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma kolmogorovDistToStdNormal_infinitePi_centered_le [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W)
    (a b : X) {m : ℕ} (hm : 1 ≤ m) (hchi : 0 < pairwiseChiSq W a b) :
    let Pinf : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ centeredLRMeasure W hW.isDiscreteMarkovKernel a b
    kolmogorovDistToStdNormal Pinf
        (fun ω ↦ (∑ j ∈ Finset.range m, ω j) / √((m : ℝ) * pairwiseChiSq W a b)) ≤
      berryEsseenConst * (Real.exp ε₀ - 1) / √((m : ℝ) * pairwiseChiSq W a b) := by
  let μZ := centeredLRMeasure W hW.isDiscreteMarkovKernel a b
  let _ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_centeredLRMeasure W hW.isDiscreteMarkovKernel a b
  let Pinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μZ
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hsub_meas : Measurable (fun r : ℝ ↦ r - 1) := by fun_prop
  have hae_bound : ∀ᵐ r ∂(lrPushforwardMeasure W hW.isDiscreteMarkovKernel a b),
      |r - 1| ≤ Real.exp ε₀ - 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_)
      (lrPushforwardMeasure_Icc_compl_eq_zero hW hpos a b)
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_compl_iff, Set.mem_Icc, not_and_or] at hr ⊢
    by_contra hmem
    push Not at hmem
    have hε₀ : 0 ≤ ε₀ := by
      have : Nonempty X := ⟨a⟩
      have : Nonempty Y := nonempty_output_of_isLDP_score hW
      exact nonneg_of_isLDP hW hpos
    have hinv_ge : 2 - Real.exp ε₀ ≤ Real.exp (-ε₀) := by
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos ε₀)]
      nlinarith [sq_nonneg (Real.exp ε₀ - 1)]
    have habs : |r - 1| ≤ Real.exp ε₀ - 1 :=
      abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  have habs3_meas : Measurable (fun z : ℝ ↦ |z| ^ 3) := (continuous_abs.pow 3).measurable
  have hint3 : Integrable (fun z : ℝ ↦ |z| ^ 3) μZ := by
    dsimp only [μZ]
    rw [centeredLRMeasure_def]
    refine (integrable_map_measure habs3_meas.aestronglyMeasurable hsub_meas.aemeasurable).mpr ?_
    refine Integrable.of_bound (by fun_prop) ((Real.exp ε₀ - 1) ^ 3) ?_
    filter_upwards [hae_bound] with r hr
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 3
  have hmean : ∫ z : ℝ, z ∂μZ = 0 := by
    dsimp only [μZ]
    rw [centeredLRMeasure_def, integral_map hsub_meas.aemeasurable (f := fun z : ℝ ↦ z)
      (by fun_prop),
      integral_lrPushforwardMeasure W hW.isDiscreteMarkovKernel a b hsub_meas,
      Finset.sum_congr rfl fun y _ ↦ show W a y * (pairwiseLR W a b y - 1) =
        W a y * pairwiseLR W a b y - W a y by ring,
      Finset.sum_sub_distrib, sum_mul_pairwiseLR hW.isDiscreteMarkovKernel hpos a b,
      hW.isDiscreteMarkovKernel.sum_eq_one a, sub_self]
  have hvar : Var[fun z : ℝ ↦ z; μZ] = pairwiseChiSq W a b := by
    rw [variance_eq_integral (X := fun z : ℝ ↦ z) aemeasurable_id, hmean]
    simp only [sub_zero]
    dsimp only [μZ]
    rw [centeredLRMeasure_def, integral_map hsub_meas.aemeasurable (by fun_prop)]
    exact integral_sq_sub_one_lrPushforwardMeasure hW.isDiscreteMarkovKernel hpos a b
  have hcube : ∫ z : ℝ, |z| ^ 3 ∂μZ ≤ (Real.exp ε₀ - 1) * pairwiseChiSq W a b := by
    dsimp only [μZ]
    rw [centeredLRMeasure_def,
      integral_map hsub_meas.aemeasurable (f := fun z : ℝ ↦ |z| ^ 3) (by fun_prop)]
    exact integral_abs_pairwiseLR_sub_one_cube_le hW hpos a b
  have hmp (j : ℕ) : MeasurePreserving (Z j) Pinf μZ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μZ) j
  have hind : iIndepFun Z Pinf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μZ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (Z j) (Z 0) Pinf Pinf :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3_0 : Integrable (fun ω ↦ |Z 0 ω| ^ 3) Pinf := by
    have hint_map : Integrable (fun z : ℝ ↦ |z| ^ 3) (Measure.map (Z 0) Pinf) := by
      rw [(hmp 0).map_eq]
      exact hint3
    exact (integrable_map_measure habs3_meas.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint_map
  have hmean_0 : ∫ ω, Z 0 ω ∂Pinf = 0 := by
    have hm_eq := integral_map (μ := Pinf) (φ := Z 0) (measurable_pi_apply 0).aemeasurable
      (f := fun z : ℝ ↦ z) (by fun_prop)
    rw [(hmp 0).map_eq] at hm_eq
    exact hm_eq.symm.trans hmean
  have hvar_0 : Var[Z 0; Pinf] = pairwiseChiSq W a b :=
    (IdentDistrib.variance_eq
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩).trans hvar
  have hcube_0 : ∫ ω, |Z 0 ω| ^ 3 ∂Pinf ≤ (Real.exp ε₀ - 1) * pairwiseChiSq W a b := by
    have hc := integral_map (μ := Pinf) (φ := Z 0) (measurable_pi_apply 0).aemeasurable
      (f := fun z : ℝ ↦ |z| ^ 3) (by fun_prop)
    rw [(hmp 0).map_eq] at hc
    exact hc.symm.trans_le hcube
  have hbe := kolmogorovDistToStdNormal_sum_le (n := m) hind hident hint3_0 hmean_0
    (hvar_0.symm ▸ hchi) hm
  have hfun_eq :
      (fun ω : ℕ → ℝ ↦ (∑ j ∈ Finset.range m, ω j) / √((m : ℝ) * pairwiseChiSq W a b)) =
        fun ω ↦ (∑ j ∈ Finset.range m, Z j ω) / (√Var[Z 0; Pinf] * √(m : ℝ)) := by
    ext ω
    rw [hvar_0, mul_comm (m : ℝ), Real.sqrt_mul hchi.le]
  change kolmogorovDistToStdNormal Pinf _ ≤ _
  rw [hfun_eq]
  refine hbe.trans ?_
  rw [hvar_0]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq_chi_pos : 0 < √(pairwiseChiSq W a b) := Real.sqrt_pos.mpr hchi
  have hsq_m_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hcube_pow : (√(pairwiseChiSq W a b)) ^ 3 =
      pairwiseChiSq W a b * √(pairwiseChiSq W a b) := by
    calc
      (√(pairwiseChiSq W a b)) ^ 3 =
          (√(pairwiseChiSq W a b)) ^ 2 * √(pairwiseChiSq W a b) := by ring
      _ = pairwiseChiSq W a b * √(pairwiseChiSq W a b) := by rw [Real.sq_sqrt hchi.le]
  calc
    berryEsseenConst * (∫ ω, |Z 0 ω| ^ 3 ∂Pinf) /
        ((√(pairwiseChiSq W a b)) ^ 3 * √(m : ℝ))
        ≤ berryEsseenConst * ((Real.exp ε₀ - 1) * pairwiseChiSq W a b) /
            ((√(pairwiseChiSq W a b)) ^ 3 * √(m : ℝ)) := by
          gcongr
          exact berryEsseenConst_pos.le
    _ = berryEsseenConst * (Real.exp ε₀ - 1) / (√(pairwiseChiSq W a b) * √(m : ℝ)) := by
          rw [hcube_pow]
          field_simp [hchi.ne', hsq_chi_pos.ne', hsq_m_pos.ne']
    _ = berryEsseenConst * (Real.exp ε₀ - 1) / √((m : ℝ) * pairwiseChiSq W a b) := by
          rw [mul_comm (m : ℝ), Real.sqrt_mul hchi.le]

private lemma nullTupleMeasure_real_eq_infinitePi_centered [Fintype Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (a b : X) (n : ℕ) {t : ℝ} :
    (nullTupleMeasure hW a n).real
        {y : (Finset.univ : Finset (Fin n → Y)) |
          ((1 / (n : ℝ)) * ∑ i : Fin n, (pairwiseLR W a b (y.1 i) - 1)) /
            canonicalGaussianScale W n a b ≤ t} =
      (Measure.infinitePi fun _ : ℕ ↦ centeredLRMeasure W hW a b).real
        {ω : ℕ → ℝ |
          ((1 / (n : ℝ)) * ∑ i : Fin n, ω i.1) / canonicalGaussianScale W n a b ≤ t} := by
  classical
  let Ysub : Type _ := (Finset.univ : Finset Y)
  let _ : MeasurableSpace (Finset.univ : Finset (Fin n → Y)) := ⊤
  let _ : MeasurableSpace Ysub := ⊤
  let _ : DiscreteMeasurableSpace Ysub := ⟨fun _ ↦ trivial⟩
  let μ₀ : Measure Ysub :=
    finsetWeightMeasure (Finset.univ : Finset Y) (W a)
      (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a)
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μ₀ := fun _ ↦
    instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _
  let μZ := centeredLRMeasure W hW a b
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μZ := fun _ ↦
    isProbabilityMeasure_centeredLRMeasure W hW a b
  let g : Ysub → ℝ := fun y ↦ pairwiseLR W a b y.1 - 1
  have hg_meas : Measurable g := Measurable.of_discrete
  have hmap_g : Measure.map g μ₀ = μZ := by
    dsimp only [μZ, μ₀]
    rw [centeredLRMeasure_def, lrPushforwardMeasure_def,
      Measure.map_map (by fun_prop) Measurable.of_discrete]
    rfl
  let Φ : (ℕ → Ysub) → (ℕ → ℝ) := fun u k ↦ g (u k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun k ↦ hg_meas.comp (measurable_pi_apply k)
  have hpi_map :
      Measure.map Φ (Measure.infinitePi fun _ : ℕ ↦ μ₀) =
        Measure.infinitePi fun _ : ℕ ↦ μZ := by
    rw [Measure.infinitePi_map_pi _ fun _ ↦ hg_meas]
    simp_rw [hmap_g]
  let S : Set (ℕ → ℝ) :=
    {ω | ((1 / (n : ℝ)) * ∑ i : Fin n, ω i.1) / canonicalGaussianScale W n a b ≤ t}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    exact (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i.1)
      _).div_const _
  have hmap_apply :
      (Measure.infinitePi fun _ : ℕ ↦ μZ).real S =
        (Measure.infinitePi fun _ : ℕ ↦ μ₀).real (Φ ⁻¹' S) := by
    rw [← hpi_map, measureReal_def, Measure.map_apply hΦ_meas hS_meas, ← measureReal_def]
  let Tfin : Set ((Finset.range n) → Ysub) :=
    {v | ((1 / (n : ℝ)) * ∑ i : Fin n, g (v ⟨i.1, Finset.mem_range.mpr i.2⟩)) /
      canonicalGaussianScale W n a b ≤ t}
  have hpre : Φ ⁻¹' S = (Finset.range n).restrict ⁻¹' Tfin := by
    ext u
    simp [S, Φ, Tfin, Finset.restrict]
  have hres_apply :
      (Measure.infinitePi fun _ : ℕ ↦ μ₀).real (Φ ⁻¹' S) =
        (Measure.pi fun _ : (Finset.range n) ↦ μ₀).real Tfin := by
    rw [hpre, measureReal_def,
      ← Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.of_discrete,
      Measure.infinitePi_map_restrict, ← measureReal_def]
  have hfw := finsetWeightMeasure_real_setOf (Finset.univ : Finset (Fin n → Y))
    (nullTupleDist W a n) (fun y _ ↦ (isProbDist_nullTupleDist hW a n).nonneg y)
    (isProbDist_nullTupleDist hW a n).sum_eq_one
    (fun y ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, (pairwiseLR W a b (y i) - 1)) /
      canonicalGaussianScale W n a b ≤ t)
  change _ = (Measure.infinitePi fun _ : ℕ ↦ μZ).real S
  rw [hmap_apply, hres_apply, nullTupleMeasure_def, hfw]
  let e : (Fin n → Y) ≃ ((Finset.range n) → Ysub) :=
    { toFun := fun y k ↦ ⟨y ⟨k.1, Finset.mem_range.mp k.2⟩, Finset.mem_univ _⟩
      invFun := fun v i ↦ (v ⟨i.1, Finset.mem_range.mpr i.2⟩).1
      left_inv := fun y ↦ funext fun i ↦ rfl
      right_inv := fun v ↦ funext fun k ↦ Subtype.ext rfl }
  have hsum_Tfin :
      (Measure.pi fun _ : (Finset.range n) ↦ μ₀).real Tfin =
        ∑ v : (Finset.range n) → Ysub,
          Tfin.indicator (fun w ↦ (Measure.pi fun _ : (Finset.range n) ↦ μ₀).real {w}) v := by
    have hcoe : (↑(Finset.univ.filter (fun v : (Finset.range n) → Ysub ↦ v ∈ Tfin)) : Set _) =
        Tfin := by ext v; simp
    rw [← hcoe, ← sum_measureReal_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ Tfin <;> simp [hv]
  rw [hsum_Tfin]
  refine Fintype.sum_bijective e e.bijective _ _ fun y ↦ ?_
  have hprob_eq :
      (Measure.pi fun _ : (Finset.range n) ↦ μ₀).real {e y} = nullTupleDist W a n y := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, nullTupleDist_def]
    refine Finset.prod_bij (fun (k : (Finset.range n)) _ ↦
        (⟨k.1, Finset.mem_range.mp k.2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext (Fin.ext_iff.mp h))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    dsimp only [μ₀, e]
    rw [finsetWeightMeasure_apply_singleton, ENNReal.toReal_ofReal (hW.nonneg a _)]
    rfl
  let P_y : (Fin n → Y) → Prop := fun z ↦
    ((1 / (n : ℝ)) * ∑ i : Fin n, (pairwiseLR W a b (z i) - 1)) /
      canonicalGaussianScale W n a b ≤ t
  by_cases hy : P_y y
  · have hey : e y ∈ Tfin := by simpa [Tfin, e, g, P_y] using hy
    have hy' : y ∈ {j | P_y j} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hey, hprob_eq]
  · have hey : e y ∉ Tfin := by simpa [Tfin, e, g, P_y] using hy
    have hy' : y ∉ {j | P_y j} := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hey]

/-- **Null Berry–Esseen inequality** (Equation `\label{eq:BE-null}`): for every $\varepsilon_0$-LDP
channel $W$ with full support, $\lambda = e^{\varepsilon_0}$, sample size $n \ge 1$, and pair
$(a, b)$ with $I_0(W, a, b) > 0$, the Kolmogorov distance between the null law of $S_{n,d}^{ab}$
and $\mathcal{N}(0, 1)$ is at most $C_{\mathrm{BE}} (\lambda - 1) / \sqrt{n I_0(W, a, b)}$. -/
theorem kolmogorovDistToStdNormal_canonicalStdScore_null_le [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W)
    (a b : X) (n : ℕ) (hn : 1 ≤ n) (hchi : 0 < pairwiseChiSq W a b) :
    @kolmogorovDistToStdNormal (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
        (nullHistMeasure hW.isDiscreteMarkovKernel a n)
        (fun N ↦ canonicalStdScore W a b n N.1) ≤
      berryEsseenConst * (Real.exp ε₀ - 1) / √((n : ℝ) * pairwiseChiSq W a b) := by
  let _ : MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y) n)) := ⊤
  let Pinf : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ centeredLRMeasure W hW.isDiscreteMarkovKernel a b
  have hbe := kolmogorovDistToStdNormal_infinitePi_centered_le hW hpos a b hn hchi
  have hkd_eq :
      @kolmogorovDistToStdNormal (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
          (nullHistMeasure hW.isDiscreteMarkovKernel a n)
          (fun N ↦ canonicalStdScore W a b n N.1) =
        kolmogorovDistToStdNormal Pinf
          (fun ω ↦ (∑ j ∈ Finset.range n, ω j) / √((n : ℝ) * pairwiseChiSq W a b)) := by
    rw [kolmogorovDistToStdNormal_def, kolmogorovDistToStdNormal_def]
    congr 1
    have hpt : ∀ t : ℝ,
        (nullHistMeasure hW.isDiscreteMarkovKernel a n).real
            {N : (Finset.univ : Finset (ValidHist (Y := Y) n)) |
              canonicalStdScore W a b n N.1 ≤ t} =
          Pinf.real {ω | (∑ j ∈ Finset.range n, ω j) / √((n : ℝ) * pairwiseChiSq W a b) ≤ t} := by
      intro t
      rw [nullHistMeasure_real_setOf hW.isDiscreteMarkovKernel a n
        (fun N ↦ canonicalStdScore W a b n N ≤ t)]
      have hset1 :
          {y : (Finset.univ : Finset (Fin n → Y)) |
              canonicalStdScore W a b n (tupleToHist y.1) ≤ t} =
            {y : (Finset.univ : Finset (Fin n → Y)) |
              ((1 / (n : ℝ)) * ∑ i : Fin n, (pairwiseLR W a b (y.1 i) - 1)) /
                canonicalGaussianScale W n a b ≤ t} := by
        ext y
        simp only [Set.mem_ofPred_eq, canonicalStdScore_def,
          canonicalCenteredLR_tupleToHist W a b hn]
      rw [hset1, nullTupleMeasure_real_eq_infinitePi_centered hW.isDiscreteMarkovKernel a b n]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, canonicalGaussianScale_def]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum_eq : ∑ i : Fin n, ω i.1 = ∑ j ∈ Finset.range n, ω j :=
        Finset.sum_bij (fun (i : Fin n) _ ↦ i.1)
          (fun i _ ↦ Finset.mem_range.mpr i.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsq_chi : √(pairwiseChiSq W a b) ≠ 0 := (Real.sqrt_pos.mpr hchi).ne'
      have hsq_n : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hmul_n : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [hsum_eq, Real.sqrt_div hchi.le, Real.sqrt_mul hn_pos.le]
      have hscalar :
          ((1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ω j) / (√(pairwiseChiSq W a b) / √(n : ℝ)) =
            (∑ j ∈ Finset.range n, ω j) / (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
        calc
          ((1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ω j) / (√(pairwiseChiSq W a b) / √(n : ℝ))
              = (∑ j ∈ Finset.range n, ω j) /
                  ((√(n : ℝ) * √(n : ℝ)) * (√(pairwiseChiSq W a b) / √(n : ℝ))) := by
                rw [hmul_n]; ring
          _ = (∑ j ∈ Finset.range n, ω j) / (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
                field_simp [hsq_chi, hsq_n]
      rw [hscalar]
    ext r
    simp only [Set.mem_range, hpt]
  rw [hkd_eq]
  exact hbe

/-- Auxiliary asymptotic growth of $n_k \to \infty$ and vanishing of the Gaussian scale
$\mu_{n_k, d_k} = \sqrt{I_{0, d_k}(a_{d_k}, b_{d_k}) / n_k} \to 0$ whenever
$n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$ for an $\varepsilon_0$-LDP family. -/
lemma tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ)
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    Tendsto (fun k ↦ (n k : ℝ)) atTop atTop ∧
      Tendsto (fun k ↦ canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
        atTop (𝓝 0) := by
  have hε₀ : 0 ≤ ε₀ := by
    have : Nonempty (X (d 0)) := ⟨a (d 0)⟩
    have : Nonempty (Y (d 0)) := nonempty_output_of_isLDP_score (hW (d 0))
    exact nonneg_of_isLDP (hW (d 0)) (hpos (d 0))
  have hchi_le : ∀ k, pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) ≤
      (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ :=
    fun k ↦ (pairwiseChiSq_le_of_isLDP (hW (d k)) (hpos (d k)) (a (d k)) (b (d k))).2
  have hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := by
    let C : ℝ := (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ + 1
    have hC_pos : 0 < C := by positivity
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hnI (max B 0 * C)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : max B 0 * C ≤ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) := hK k hk
    have h2 : (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) ≤ (n k : ℝ) * C :=
      mul_le_mul_of_nonneg_left (by linarith [hchi_le k]) (Nat.cast_nonneg _)
    exact (le_max_left B 0).trans (le_of_mul_le_mul_right (h1.trans h2) hC_pos)
  refine ⟨hn_top, squeeze_zero (fun _ ↦ Real.sqrt_nonneg _)
    (fun k ↦ canonicalGaussianScale_le_of_isLDP hε₀ (hW (d k)) (hpos (d k)) (n k)
      (a (d k)) (b (d k))) ?_⟩
  refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_)
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hn_top ((max B 0) ^ 2 / Real.exp ε₀)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : (max B 0) ^ 2 ≤ Real.exp ε₀ * (n k : ℝ) := by
    have := hK k hk
    rwa [div_le_iff₀' (Real.exp_pos ε₀)] at this
  calc
    B ≤ max B 0 := le_max_left B 0
    _ = √((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
    _ ≤ √(Real.exp ε₀ * (n k : ℝ)) := Real.sqrt_le_sqrt h1

private lemma tendsto_sqrt_atTop_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ √(f k)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hf ((max B 0) ^ 2)
    refine ⟨K, fun k hk ↦ ?_⟩
    calc
      B ≤ max B 0 := le_max_left B 0
      _ = √((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ √(f k) := Real.sqrt_le_sqrt (hK k hk)

/-- **Null central limit theorem** (Equation `\label{eq:null-clt}`): along any sequence
$(n_k, d_k)$ with $n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$, the standardized canonical score
$S_{n_k, d_k}^{a_{d_k} b_{d_k}}$ converges in distribution under $P_{n_k, d_k}$ to
$\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_canonicalStdScore_null
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ)
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
      (fun _ ↦ ⊤) _ _ _ _
      (fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1)
      atTop id
      (fun k ↦ nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
      (fun k ↦ isProbabilityMeasure_nullHistMeasure
        (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
      (gaussianReal 0 1) inferInstance := by
  let _ : ∀ k, MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) :=
    fun _ ↦ ⊤
  let _ : ∀ k, IsProbabilityMeasure
      (nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)) :=
    fun k ↦ isProbabilityMeasure_nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero
    (fun k ↦ (measurable_of_finite _).aemeasurable)
    ⟨aemeasurable_id, Measure.map_id⟩]
  have hrhs_zero :
      Tendsto (fun k ↦ berryEsseenConst * (Real.exp ε₀ - 1) /
        √((n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_of_tendsto_atTop hnI)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦
      Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact abs_nonneg _))
    ?_ hrhs_zero
  filter_upwards [hnI.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  have hn_pos : 1 ≤ n k := by
    by_contra h0
    have hn0 : n k = 0 := by omega
    simp [hn0] at hk
  have hchi_pos : 0 < pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) :=
    pos_of_mul_pos_right hk (Nat.cast_nonneg _)
  simpa only [kolmogorovDistToStdNormal_def, stdNormalCdf_def] using
    kolmogorovDistToStdNormal_canonicalStdScore_null_le
      (hW (d k)) (hpos (d k)) (a (d k)) (b (d k)) (n k) hn_pos hchi_pos

/-- Expectation of the distinguished user's centered likelihood ratio $w_{ab}(Y_{i_0}) - 1$ under
the alternative $n$-tuple law `altTupleMeasureAt` equals $I_0(W, a, b)$
(Equation `\label{eq:special-mean}`). -/
theorem integral_pairwiseLR_sub_one_altTupleMeasureAt [Fintype Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) :
    ∫ y, (pairwiseLR W a b (y.1 i₀) - 1) ∂(altTupleMeasureAt hW a b i₀) =
      pairwiseChiSq W a b := by
  classical
  have hint := integral_finsetWeightMeasure (Finset.univ : Finset (Fin n → Y))
    (altTupleDistAt W a b i₀)
    (fun y _ ↦ (isProbDist_altTupleDistAt hW a b i₀).nonneg y)
    (isProbDist_altTupleDistAt hW a b i₀).sum_eq_one
    (fun y ↦ pairwiseLR W a b (y i₀) - 1)
  rw [altTupleMeasureAt_def, hint]
  simp only [altTupleDistAt_def]
  have hfact :
      ∑ y : Fin n → Y,
          (W b (y i₀) * ∏ i ∈ Finset.univ.erase i₀, W a (y i)) *
            (pairwiseLR W a b (y i₀) - 1) =
        (∑ z : Y, W b z * (pairwiseLR W a b z - 1)) *
          ∑ u : {i : Fin n // i ≠ i₀} → Y, ∏ j, W a (u j) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (Fin n → Y) ≃ Y × ({i : Fin n // i ≠ i₀} → Y) :=
      { toFun := fun y ↦ (y i₀, fun j ↦ y j.1)
        invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun y ↦ funext fun i ↦ by
          dsimp
          split_ifs with h <;> simp [h]
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by
          dsimp
          split_ifs with h
          · exact (j.2 h).elim
          · rfl) }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_bijective e e.bijective _ _ fun y ↦ ?_
    have hprod :
        ∏ i ∈ Finset.univ.erase i₀, W a (y i) =
          ∏ j : {i : Fin n // i ≠ i₀}, W a (y j.1) := by
      refine (Finset.prod_bij (fun (j : {i : Fin n // i ≠ i₀}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    change (W b (y i₀) * ∏ i ∈ Finset.univ.erase i₀, W a (y i)) * (pairwiseLR W a b (y i₀) - 1) =
      W b (y i₀) * (pairwiseLR W a b (y i₀) - 1) * ∏ j : {i : Fin n // i ≠ i₀}, W a (y j.1)
    rw [hprod]
    ring
  have hrest_one : ∑ u : {i : Fin n // i ≠ i₀} → Y, ∏ j, W a (u j) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ hW.sum_eq_one a
  rw [hfact, hrest_one, mul_one, sum_alt_mul_pairwiseLR_sub_one hW hpos a b]

/-- Decomposition of the shifted alternative standardized score
$S_{n,d}^{ab}(\mathrm{tupleToHist}(y)) - \sqrt{I_{0,d}(a, b) / n}$ for $n \ge 2$ into the rescaled
$(n - 1)$-term sum $c_n A_{n,d}$ plus the single-user remainder $B_{n,d}$
(Equation `\label{eq:alt-decomp}`). -/
theorem canonicalStdScore_sub_canonicalGaussianScale_tupleToHist [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) {n : ℕ} (hn : 2 ≤ n) (hchi : 0 < pairwiseChiSq W a b)
    (i₀ : Fin n) (y : Fin n → Y) :
    canonicalStdScore W a b n (tupleToHist y) - canonicalGaussianScale W n a b =
      √(((n : ℝ) - 1) / (n : ℝ)) *
          ((∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
            √(((n : ℝ) - 1) * pairwiseChiSq W a b)) +
        ((pairwiseLR W a b (y i₀) - 1) - pairwiseChiSq W a b) /
          √((n : ℝ) * pairwiseChiSq W a b) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq_chi : √(pairwiseChiSq W a b) ≠ 0 := (Real.sqrt_pos.mpr hchi).ne'
  have hsq_n : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq_nm1 : √((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hnm1_pos).ne'
  rw [canonicalStdScore_def, canonicalCenteredLR_tupleToHist W a b hn1,
    canonicalGaussianScale_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    Real.sqrt_div hchi.le, Real.sqrt_div hnm1_pos.le,
    Real.sqrt_mul hnm1_pos.le, Real.sqrt_mul hn_pos.le]
  have hmul_n : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hterm1 :
      ((1 / (n : ℝ)) * ((pairwiseLR W a b (y i₀) - 1) +
        ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1))) /
          (√(pairwiseChiSq W a b) / √(n : ℝ)) =
        ((pairwiseLR W a b (y i₀) - 1) +
          ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
          (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
    calc
      ((1 / (n : ℝ)) * ((pairwiseLR W a b (y i₀) - 1) +
          ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1))) /
            (√(pairwiseChiSq W a b) / √(n : ℝ))
          = ((pairwiseLR W a b (y i₀) - 1) +
              ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
              ((√(n : ℝ) * √(n : ℝ)) * (√(pairwiseChiSq W a b) / √(n : ℝ))) := by
            rw [hmul_n]; ring
      _ = ((pairwiseLR W a b (y i₀) - 1) +
            ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
            (√(n : ℝ) * √(pairwiseChiSq W a b)) := by field_simp [hsq_chi, hsq_n]
  have hterm2 :
      √(pairwiseChiSq W a b) / √(n : ℝ) =
        pairwiseChiSq W a b / (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
    calc
      √(pairwiseChiSq W a b) / √(n : ℝ)
          = (√(pairwiseChiSq W a b) * √(pairwiseChiSq W a b)) /
              (√(n : ℝ) * √(pairwiseChiSq W a b)) := by field_simp [hsq_chi, hsq_n]
      _ = pairwiseChiSq W a b / (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
            rw [Real.mul_self_sqrt hchi.le]
  have hterm3 :
      (√((n : ℝ) - 1) / √(n : ℝ)) *
          ((∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
            (√((n : ℝ) - 1) * √(pairwiseChiSq W a b))) =
        (∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y i) - 1)) /
          (√(n : ℝ) * √(pairwiseChiSq W a b)) := by
    field_simp [hsq_chi, hsq_n, hsq_nm1]
  rw [hterm1, hterm2, hterm3]
  ring

/-- Gaussian scale-perturbation estimate (Equation `\label{eq:normal-scale}`): for every
$n \ge 2$, setting $c_n = \sqrt{(n - 1) / n}$, we have
$\sup_{t \in \mathbb{R}} |\Phi(t / c_n) - \Phi(t)| \le 1 / (n - 1)$. -/
theorem abs_stdNormalCdf_div_sqrt_sub_le {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |stdNormalCdf (t / √(((n : ℝ) - 1) / (n : ℝ))) - stdNormalCdf t| ≤ 1 / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set c : ℝ := √(((n : ℝ) - 1) / (n : ℝ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hnm1_pos hn_pos)
  have hc_lt_one : c < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (div_nonneg hnm1_pos.le hn_pos.le)
      ((div_lt_one hn_pos).mpr (by linarith))
  have hc_inv_gt : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt_one
  have hinv_sub : c⁻¹ - 1 ≤ 1 / ((n : ℝ) - 1) := by
    have hc_sq : c ^ 2 = ((n : ℝ) - 1) / (n : ℝ) :=
      Real.sq_sqrt (div_nonneg hnm1_pos.le hn_pos.le)
    have hinv_sq : (c⁻¹) ^ 2 - 1 = 1 / ((n : ℝ) - 1) := by
      rw [inv_pow, hc_sq]
      field_simp [hnm1_pos.ne', hn_pos.ne']
      ring
    calc
      c⁻¹ - 1 ≤ (c⁻¹ - 1) * (c⁻¹ + 1) :=
        le_mul_of_one_le_right (by linarith) (by linarith)
      _ = (c⁻¹) ^ 2 - 1 := by ring
      _ = 1 / ((n : ℝ) - 1) := hinv_sq
  have hnonneg_case : ∀ x : ℝ, 0 ≤ x →
      |stdNormalCdf (x / c) - stdNormalCdf x| ≤ 1 / ((n : ℝ) - 1) := by
    intro x hx
    have hx_le : x ≤ x / c := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right hx hc_inv_gt.le
    have hderiv : ∀ u ∈ Set.Icc x (x / c),
        HasDerivWithinAt stdNormalCdf (gaussianPDFReal 0 1 u) (Set.Icc x (x / c)) u := by
      intro u _
      have hd := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
      have hfun : cdf (gaussianReal 0 1) = stdNormalCdf :=
        funext fun z ↦ (stdNormalCdf_def z).symm
      rw [hfun] at hd
      exact hd.hasDerivWithinAt
    have hbound : ∀ u ∈ Set.Icc x (x / c), ‖gaussianPDFReal 0 1 u‖ ≤ gaussianPDFReal 0 1 x := by
      intro u hu
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
      exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hx (hx.trans hu.1) hu.1
    have hmvt := (convex_Icc x (x / c)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hx_le)] at hmvt
    have hx_pdf : x * gaussianPDFReal 0 1 x ≤ 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsq_pi : 1 ≤ √(2 * Real.pi) := by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
      have hexp_le : x * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
        have h1 : x ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
        have h2 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (x ^ 2 / 2)]
        have h3 : x * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      calc
        x * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
            = (√(2 * Real.pi))⁻¹ * (x * Real.exp (-(x ^ 2 / 2))) := by ring
        _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hsq_pi) hexp_le (by positivity) zero_le_one
        _ = 1 := mul_one 1
    calc
      |stdNormalCdf (x / c) - stdNormalCdf x|
          ≤ gaussianPDFReal 0 1 x * (x / c - x) := hmvt
      _ = (c⁻¹ - 1) * (x * gaussianPDFReal 0 1 x) := by rw [div_eq_mul_inv]; ring
      _ ≤ (1 / ((n : ℝ) - 1)) * 1 :=
            mul_le_mul hinv_sub hx_pdf (mul_nonneg hx (gaussianPDFReal_nonneg 0 1 x))
              (by positivity)
      _ = 1 / ((n : ℝ) - 1) := mul_one _
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg_case t ht
  · have hneg := hnonneg_case (-t) (by linarith)
    have hsym1 : stdNormalCdf (-t / c) = 1 - stdNormalCdf (t / c) := by
      rw [neg_div, stdNormalCdf_def, stdNormalCdf_def,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have hsym2 : stdNormalCdf (-t) = 1 - stdNormalCdf t := by
      rw [stdNormalCdf_def, stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rw [hsym1, hsym2] at hneg
    simpa [abs_sub_comm] using hneg

private noncomputable def altCenteredLRMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) : Measure ℝ :=
  @Measure.map _ _ (⊤ : MeasurableSpace (Finset.univ : Finset Y)) _
    (fun y : (Finset.univ : Finset Y) ↦ pairwiseLR W a b y.1 - 1)
    (finsetWeightMeasure (Finset.univ : Finset Y) (W b)
      (fun y _ ↦ hW.nonneg b y) (hW.sum_eq_one b))

private lemma altCenteredLRMeasure_def [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) :
    altCenteredLRMeasure W hW a b =
      @Measure.map _ _ (⊤ : MeasurableSpace (Finset.univ : Finset Y)) _
        (fun y : (Finset.univ : Finset Y) ↦ pairwiseLR W a b y.1 - 1)
        (finsetWeightMeasure (Finset.univ : Finset Y) (W b)
          (fun y _ ↦ hW.nonneg b y) (hW.sum_eq_one b)) :=
  rfl

private lemma isProbabilityMeasure_altCenteredLRMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) :
    IsProbabilityMeasure (altCenteredLRMeasure W hW a b) :=
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  let _ := @instIsProbabilityMeasureFinsetWeightMeasure Y (Finset.univ : Finset Y) (W b)
    (fun y _ ↦ hW.nonneg b y) (hW.sum_eq_one b)
  ⟨by rw [altCenteredLRMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma altCenteredLRMeasure_ae_bound [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    ∀ᵐ z ∂(altCenteredLRMeasure W hW.isDiscreteMarkovKernel a b), |z| ≤ Real.exp ε₀ - 1 := by
  let Ysub : Type _ := (Finset.univ : Finset Y)
  let _ : MeasurableSpace Ysub := ⊤
  let _ : DiscreteMeasurableSpace Ysub := ⟨fun _ ↦ trivial⟩
  have hm : MeasurableSet {z : ℝ | ¬ |z| ≤ Real.exp ε₀ - 1} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff, altCenteredLRMeasure_def, Measure.map_apply Measurable.of_discrete hm]
  convert measure_empty (μ := finsetWeightMeasure (Finset.univ : Finset Y) (W b)
    (fun y _ ↦ hW.isDiscreteMarkovKernel.nonneg b y)
    (hW.isDiscreteMarkovKernel.sum_eq_one b))
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact abs_pairwiseLR_sub_one_le_of_isLDP hW hpos a b y.1

private lemma altTupleMeasureAt_real_eq_prod [Fintype Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (a b : X) {m : ℕ}
    (i₀ : Fin (m + 1)) {c d s t : ℝ} :
    (altTupleMeasureAt hW a b i₀).real
        {y : (Finset.univ : Finset (Fin (m + 1) → Y)) |
          c * ((∑ j : Fin m, (pairwiseLR W a b (y.1 (i₀.succAbove j)) - 1)) / d) +
            ((pairwiseLR W a b (y.1 i₀) - 1) - pairwiseChiSq W a b) / s ≤ t} =
      ((Measure.infinitePi fun _ : ℕ ↦ centeredLRMeasure W hW a b).prod
        (altCenteredLRMeasure W hW a b)).real
        {p : (ℕ → ℝ) × ℝ |
          c * ((∑ j : Fin m, p.1 j.1) / d) + (p.2 - pairwiseChiSq W a b) / s ≤ t} := by
  classical
  let Ysub : Type _ := (Finset.univ : Finset Y)
  let _ : MeasurableSpace (Finset.univ : Finset (Fin (m + 1) → Y)) := ⊤
  let _ : MeasurableSpace Ysub := ⊤
  let _ : DiscreteMeasurableSpace Ysub := ⟨fun _ ↦ trivial⟩
  let μ₀ : Measure Ysub :=
    finsetWeightMeasure (Finset.univ : Finset Y) (W a)
      (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a)
  let μ₁ : Measure Ysub :=
    finsetWeightMeasure (Finset.univ : Finset Y) (W b)
      (fun y _ ↦ hW.nonneg b y) (hW.sum_eq_one b)
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μ₀ := fun _ ↦
    instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _
  let _ : IsProbabilityMeasure μ₁ :=
    instIsProbabilityMeasureFinsetWeightMeasure _ _ _ _
  let μZ := centeredLRMeasure W hW a b
  let μZ' := altCenteredLRMeasure W hW a b
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μZ := fun _ ↦
    isProbabilityMeasure_centeredLRMeasure W hW a b
  let _ : IsProbabilityMeasure μZ' :=
    isProbabilityMeasure_altCenteredLRMeasure W hW a b
  let g : Ysub → ℝ := fun y ↦ pairwiseLR W a b y.1 - 1
  have hg_meas : Measurable g := Measurable.of_discrete
  have hmap_g0 : Measure.map g μ₀ = μZ := by
    dsimp only [μZ, μ₀]
    rw [centeredLRMeasure_def, lrPushforwardMeasure_def,
      Measure.map_map (by fun_prop) Measurable.of_discrete]
    rfl
  have hmap_g1 : Measure.map g μ₁ = μZ' := rfl
  let Φ : (ℕ → Ysub) × Ysub → (ℕ → ℝ) × ℝ := Prod.map (fun u k ↦ g (u k)) g
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_iff.mpr fun k ↦ hg_meas.comp (measurable_pi_apply k)).prodMap hg_meas
  have hprod_map :
      Measure.map Φ ((Measure.infinitePi fun _ : ℕ ↦ μ₀).prod μ₁) =
        (Measure.infinitePi fun _ : ℕ ↦ μZ).prod μZ' := by
    have h1 : Measure.map (fun u : ℕ → Ysub ↦ fun k ↦ g (u k))
        (Measure.infinitePi fun _ : ℕ ↦ μ₀) = Measure.infinitePi fun _ : ℕ ↦ μZ := by
      rw [Measure.infinitePi_map_pi _ fun _ ↦ hg_meas]
      simp_rw [hmap_g0]
    have hpm := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₁
      (f := fun u : ℕ → Ysub ↦ fun k ↦ g (u k)) (g := g)
      (measurable_pi_iff.mpr fun k ↦ hg_meas.comp (measurable_pi_apply k)) hg_meas
    exact hpm.symm.trans (by rw [h1, hmap_g1])
  let S : Set ((ℕ → ℝ) × ℝ) :=
    {p | c * ((∑ j : Fin m, p.1 j.1) / d) + (p.2 - pairwiseChiSq W a b) / s ≤ t}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    refine Measurable.add ?_ ((measurable_snd.sub_const _).div_const _)
    exact Measurable.const_mul
      ((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j.1).comp measurable_fst).div_const
        _) _
  let res : ((ℕ → Ysub) × Ysub) → ((Finset.range m) → Ysub) × Ysub :=
    Prod.map (Finset.range m).restrict id
  have hres_meas : Measurable res := (Finset.measurable_restrict _).prodMap measurable_id
  let Tfin : Set (((Finset.range m) → Ysub) × Ysub) :=
    {w | c * ((∑ j : Fin m, g (w.1 ⟨j.1, Finset.mem_range.mpr j.2⟩)) / d) +
      (g w.2 - pairwiseChiSq W a b) / s ≤ t}
  have hpre : Φ ⁻¹' S = res ⁻¹' Tfin := by
    ext q
    simp [S, Φ, res, Tfin, Finset.restrict]
  have hres_map :
      Measure.map res ((Measure.infinitePi fun _ : ℕ ↦ μ₀).prod μ₁) =
        (Measure.pi fun _ : (Finset.range m) ↦ μ₀).prod μ₁ := by
    have hrm := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₁
      (f := (Finset.range m).restrict) (g := id)
      (Finset.measurable_restrict _) measurable_id
    exact hrm.symm.trans (by rw [Measure.infinitePi_map_restrict, Measure.map_id])
  have hmap_S :
      ((Measure.infinitePi fun _ : ℕ ↦ μZ).prod μZ').real S =
        ((Measure.pi fun _ : (Finset.range m) ↦ μ₀).prod μ₁).real Tfin := by
    rw [← hprod_map, measureReal_def, Measure.map_apply hΦ_meas hS_meas,
      hpre, ← Measure.map_apply hres_meas MeasurableSet.of_discrete, hres_map, ← measureReal_def]
  have hfw := finsetWeightMeasure_real_setOf (Finset.univ : Finset (Fin (m + 1) → Y))
    (altTupleDistAt W a b i₀)
    (fun y _ ↦ (isProbDist_altTupleDistAt hW a b i₀).nonneg y)
    (isProbDist_altTupleDistAt hW a b i₀).sum_eq_one
    (fun y ↦ c * ((∑ j : Fin m, (pairwiseLR W a b (y (i₀.succAbove j)) - 1)) / d) +
      ((pairwiseLR W a b (y i₀) - 1) - pairwiseChiSq W a b) / s ≤ t)
  change _ = ((Measure.infinitePi fun _ : ℕ ↦ μZ).prod μZ').real S
  rw [hmap_S, altTupleMeasureAt_def, hfw]
  let e : (Fin (m + 1) → Y) ≃ (((Finset.range m) → Ysub) × Ysub) :=
    { toFun := fun y ↦
        (fun k ↦ ⟨y (i₀.succAbove ⟨k.1, Finset.mem_range.mp k.2⟩), Finset.mem_univ _⟩,
         ⟨y i₀, Finset.mem_univ _⟩)
      invFun := fun w ↦
        i₀.insertNth w.2.1 (fun j : Fin m ↦ (w.1 ⟨j.1, Finset.mem_range.mpr j.2⟩).1)
      left_inv := fun y ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp
      right_inv := fun w ↦ by
        ext k <;> simp }
  have hsum_Tfin :
      ((Measure.pi fun _ : (Finset.range m) ↦ μ₀).prod μ₁).real Tfin =
        ∑ v : ((Finset.range m) → Ysub) × Ysub,
          Tfin.indicator
            (fun w ↦ ((Measure.pi fun _ : (Finset.range m) ↦ μ₀).prod μ₁).real {w}) v := by
    have hcoe :
        (↑(Finset.univ.filter (fun v : ((Finset.range m) → Ysub) × Ysub ↦ v ∈ Tfin)) : Set _) =
          Tfin := by ext v; simp
    rw [← hcoe, ← sum_measureReal_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ Tfin <;> simp [hv]
  rw [hsum_Tfin]
  refine Fintype.sum_bijective e e.bijective _ _ fun y ↦ ?_
  have hprob_eq :
      ((Measure.pi fun _ : (Finset.range m) ↦ μ₀).prod μ₁).real {e y} =
        altTupleDistAt W a b i₀ y := by
    have hpair : ({e y} : Set (((Finset.range m) → Ysub) × Ysub)) =
        {(e y).1} ×ˢ {(e y).2} := by ext p; simp [Prod.ext_iff]
    rw [measureReal_def, hpair, Measure.prod_prod, Measure.pi_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_prod, altTupleDistAt_def, mul_comm]
    have hb_eq : (μ₁ {(e y).2}).toReal = W b (y i₀) := by
      dsimp only [μ₁, e]
      rw [finsetWeightMeasure_apply_singleton, ENNReal.toReal_ofReal (hW.nonneg b _)]
      rfl
    rw [hb_eq]
    congr 1
    refine Finset.prod_bij
      (fun (k : (Finset.range m)) _ ↦ i₀.succAbove ⟨k.1, Finset.mem_range.mp k.2⟩)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ _, Finset.mem_univ _⟩)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext (Fin.ext_iff.mp (i₀.succAbove_right_injective h)))
      (fun i hi ↦ ?_)
      (fun k _ ↦ ?_)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
      exact ⟨⟨j.1, Finset.mem_range.mpr j.2⟩, Finset.mem_univ _, rfl⟩
    · dsimp only [μ₀, e]
      rw [finsetWeightMeasure_apply_singleton, ENNReal.toReal_ofReal (hW.nonneg a _)]
      rfl
  let P_y : (Fin (m + 1) → Y) → Prop := fun z ↦
    c * ((∑ j : Fin m, (pairwiseLR W a b (z (i₀.succAbove j)) - 1)) / d) +
      ((pairwiseLR W a b (z i₀) - 1) - pairwiseChiSq W a b) / s ≤ t
  by_cases hy : P_y y
  · have hey : e y ∈ Tfin := by simpa [Tfin, e, g, P_y] using hy
    have hy' : y ∈ {j | P_y j} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hey, hprob_eq]
  · have hey : e y ∉ Tfin := by simpa [Tfin, e, g, P_y] using hy
    have hy' : y ∉ {j | P_y j} := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hey]

/-- **Alternative Kolmogorov bound** (Equation `\label{eq:alt-bound}`): for every
$\varepsilon_0$-LDP channel $W$ with full support, $\lambda = e^{\varepsilon_0}$, sample size
$n \ge 2$, user index $i_0 \in \mathrm{Fin}\,n$, and pair $(a, b)$ with $I_0(W, a, b) > 0$,
$$d_K\!\left(S_{n,d}^{ab} - \sqrt{I_{0,d}(a,b)/n},\, \mathcal{N}(0,1)\right) \le
C_{\mathrm{BE}} \frac{\lambda - 1}{\sqrt{(n - 1) I_{0,d}(a,b)}} + \frac{1}{n - 1} +
\sqrt{\frac{2}{\pi}} \frac{2(\lambda - 1)}{\sqrt{n I_{0,d}(a,b)}}$$
under $Q_{n,d}^{ab}$. -/
theorem kolmogorovDistToStdNormal_canonicalStdScore_sub_alt_le [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (hn : 2 ≤ n) (hchi : 0 < pairwiseChiSq W a b) (i₀ : Fin n) :
    @kolmogorovDistToStdNormal (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
        (altHistMeasure hW.isDiscreteMarkovKernel a b i₀)
        (fun N ↦ canonicalStdScore W a b n N.1 - canonicalGaussianScale W n a b) ≤
      berryEsseenConst * (Real.exp ε₀ - 1) / √(((n : ℝ) - 1) * pairwiseChiSq W a b) +
        1 / ((n : ℝ) - 1) +
        √(2 / Real.pi) * (2 * (Real.exp ε₀ - 1) / √((n : ℝ) * pairwiseChiSq W a b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm1 : 1 ≤ m := by omega
  let _ : MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y) (m + 1))) := ⊤
  let μZ := centeredLRMeasure W hW.isDiscreteMarkovKernel a b
  let μZ' := altCenteredLRMeasure W hW.isDiscreteMarkovKernel a b
  let _ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_centeredLRMeasure W hW.isDiscreteMarkovKernel a b
  let _ : IsProbabilityMeasure μZ' :=
    isProbabilityMeasure_altCenteredLRMeasure W hW.isDiscreteMarkovKernel a b
  let Pinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μZ
  let Pprod : Measure ((ℕ → ℝ) × ℝ) := Pinf.prod μZ'
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast (by omega : 0 < m + 1)
  have hm_cast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  set c : ℝ := √((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [hm_cast]
    exact Real.sqrt_pos.mpr (div_pos hm_pos hn_pos)
  let A : (ℕ → ℝ) → ℝ := fun ω ↦
    (∑ j ∈ Finset.range m, ω j) / √((m : ℝ) * pairwiseChiSq W a b)
  let Xprod : (ℕ → ℝ) × ℝ → ℝ := fun p ↦ c * A p.1
  let Yprod : (ℕ → ℝ) × ℝ → ℝ := fun p ↦ (p.2 - pairwiseChiSq W a b) /
    √(((m + 1 : ℕ) : ℝ) * pairwiseChiSq W a b)
  have hA_be : kolmogorovDistToStdNormal Pinf A ≤
      berryEsseenConst * (Real.exp ε₀ - 1) / √((((m + 1 : ℕ) : ℝ) - 1) * pairwiseChiSq W a b) := by
    rw [hm_cast]
    exact kolmogorovDistToStdNormal_infinitePi_centered_le hW hpos a b hm1 hchi
  have hbdd_A : BddAbove (Set.range fun t : ℝ ↦ |Pinf.real {ω | A ω ≤ t} - stdNormalCdf t|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hprob : Pinf.real {ω | A ω ≤ u} ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hcdf := stdNormalCdf_mem_Icc u
    rw [abs_le]
    exact ⟨by linarith [hprob.1, hcdf.2], by linarith [hprob.2, hcdf.1]⟩
  have hXprod_kd : kolmogorovDistToStdNormal Pprod Xprod ≤
      berryEsseenConst * (Real.exp ε₀ - 1) / √((((m + 1 : ℕ) : ℝ) - 1) * pairwiseChiSq W a b) +
        1 / (((m + 1 : ℕ) : ℝ) - 1) := by
    rw [kolmogorovDistToStdNormal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    dsimp only
    have hset : {p : (ℕ → ℝ) × ℝ | Xprod p ≤ t} = {ω : ℕ → ℝ | A ω ≤ t / c} ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, Xprod]
      exact (le_div_iff₀' hc_pos).symm
    have hprob_eq : Pprod.real {p | Xprod p ≤ t} = Pinf.real {ω | A ω ≤ t / c} := by
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
      rfl
    rw [hprob_eq]
    have h1 : |Pinf.real {ω | A ω ≤ t / c} - stdNormalCdf (t / c)| ≤
        kolmogorovDistToStdNormal Pinf A := by
      rw [kolmogorovDistToStdNormal_def]
      exact le_csSup hbdd_A ⟨t / c, rfl⟩
    have h2 : |stdNormalCdf (t / c) - stdNormalCdf t| ≤ 1 / (((m + 1 : ℕ) : ℝ) - 1) :=
      abs_stdNormalCdf_div_sqrt_sub_le hn t
    calc
      |Pinf.real {ω | A ω ≤ t / c} - stdNormalCdf t|
          ≤ |Pinf.real {ω | A ω ≤ t / c} - stdNormalCdf (t / c)| +
              |stdNormalCdf (t / c) - stdNormalCdf t| := abs_sub_le _ _ _
      _ ≤ kolmogorovDistToStdNormal Pinf A + 1 / (((m + 1 : ℕ) : ℝ) - 1) := add_le_add h1 h2
      _ ≤ berryEsseenConst * (Real.exp ε₀ - 1) /
            √((((m + 1 : ℕ) : ℝ) - 1) * pairwiseChiSq W a b) +
            1 / (((m + 1 : ℕ) : ℝ) - 1) := add_le_add hA_be le_rfl
  have hε₀ : 0 ≤ ε₀ := by
    have : Nonempty X := ⟨a⟩
    have : Nonempty Y := nonempty_output_of_isLDP_score hW
    exact nonneg_of_isLDP hW hpos
  have hlam_ge : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  set η : ℝ := 2 * (Real.exp ε₀ - 1) / √(((m + 1 : ℕ) : ℝ) * pairwiseChiSq W a b)
  have hη_nn : 0 ≤ η := by positivity
  have hYprod_ae : ∀ᵐ p ∂Pprod, |Yprod p| ≤ η := by
    have hae2 : ∀ᵐ z ∂μZ', |z| ≤ Real.exp ε₀ - 1 := altCenteredLRMeasure_ae_bound hW hpos a b
    have hprod_ae : ∀ᵐ p : (ℕ → ℝ) × ℝ ∂Pprod, |p.2| ≤ Real.exp ε₀ - 1 := by
      rw [ae_iff] at hae2 ⊢
      have hset_eq : {p : (ℕ → ℝ) × ℝ | ¬ |p.2| ≤ Real.exp ε₀ - 1} =
          Set.univ ×ˢ {z : ℝ | ¬ |z| ≤ Real.exp ε₀ - 1} := by
        ext p; simp
      rw [hset_eq, Measure.prod_prod, hae2, mul_zero]
    filter_upwards [hprod_ae] with p hp
    have hchi_le : pairwiseChiSq W a b ≤ Real.exp ε₀ - 1 := by
      have h1 := (pairwiseChiSq_le_of_isLDP hW hpos a b).2
      have h2 : (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ ≤ Real.exp ε₀ - 1 := by
        rw [div_le_iff₀ (Real.exp_pos ε₀)]
        nlinarith [sq_nonneg (Real.exp ε₀ - 1)]
      exact h1.trans h2
    have hden_pos : 0 < √(((m + 1 : ℕ) : ℝ) * pairwiseChiSq W a b) :=
      Real.sqrt_pos.mpr (mul_pos hn_pos hchi)
    dsimp only [Yprod, η]
    rw [abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc
      |p.2 - pairwiseChiSq W a b| ≤ |p.2| + |pairwiseChiSq W a b| := abs_sub _ _
      _ = |p.2| + pairwiseChiSq W a b := by rw [abs_of_pos hchi]
      _ ≤ 2 * (Real.exp ε₀ - 1) := by linarith
  have hpert := kolmogorovDistToStdNormal_add_le (P := Pprod) (X := Xprod) (Y := Yprod)
    hη_nn hYprod_ae
  have hkd_eq :
      @kolmogorovDistToStdNormal (Finset.univ : Finset (ValidHist (Y := Y) (m + 1))) ⊤
          (altHistMeasure hW.isDiscreteMarkovKernel a b i₀)
          (fun N ↦ canonicalStdScore W a b (m + 1) N.1 -
            canonicalGaussianScale W (m + 1) a b) =
        kolmogorovDistToStdNormal Pprod (fun p ↦ Xprod p + Yprod p) := by
    rw [kolmogorovDistToStdNormal_def, kolmogorovDistToStdNormal_def]
    congr 1
    have hpt_prob : ∀ t : ℝ,
        (altHistMeasure hW.isDiscreteMarkovKernel a b i₀).real
            {N : (Finset.univ : Finset (ValidHist (Y := Y) (m + 1))) |
              canonicalStdScore W a b (m + 1) N.1 - canonicalGaussianScale W (m + 1) a b ≤ t} =
          Pprod.real {p | Xprod p + Yprod p ≤ t} := by
      intro t
      rw [altHistMeasure_real_setOf hW.isDiscreteMarkovKernel a b i₀
        (fun N ↦ canonicalStdScore W a b (m + 1) N - canonicalGaussianScale W (m + 1) a b ≤ t)]
      have heq_set :
          {y : (Finset.univ : Finset (Fin (m + 1) → Y)) |
              canonicalStdScore W a b (m + 1) (tupleToHist y.1) -
                canonicalGaussianScale W (m + 1) a b ≤ t} =
            {y : (Finset.univ : Finset (Fin (m + 1) → Y)) |
              c * ((∑ j : Fin m, (pairwiseLR W a b (y.1 (i₀.succAbove j)) - 1)) /
                  √((m : ℝ) * pairwiseChiSq W a b)) +
                ((pairwiseLR W a b (y.1 i₀) - 1) - pairwiseChiSq W a b) /
                  √(((m + 1 : ℕ) : ℝ) * pairwiseChiSq W a b) ≤ t} := by
        ext y
        simp only [Set.mem_ofPred_eq,
          canonicalStdScore_sub_canonicalGaussianScale_tupleToHist W a b hn hchi i₀ y.1]
        have hc_eq : √((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) = c := rfl
        rw [hc_eq, hm_cast]
        have herase :
            ∑ i ∈ Finset.univ.erase i₀, (pairwiseLR W a b (y.1 i) - 1) =
              ∑ j : Fin m, (pairwiseLR W a b (y.1 (i₀.succAbove j)) - 1) := by
          refine (Finset.sum_bij (fun (j : Fin m) _ ↦ i₀.succAbove j)
            (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ i₀.succAbove_right_injective h)
            (fun i hi ↦ ?_)
            (fun _ _ ↦ rfl)).symm
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
          exact ⟨j, Finset.mem_univ _, rfl⟩
        rw [herase]
      rw [heq_set, altTupleMeasureAt_real_eq_prod hW.isDiscreteMarkovKernel a b i₀]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, Xprod, Yprod, A]
      have hsum_eq : ∑ j : Fin m, p.1 j.1 = ∑ j ∈ Finset.range m, p.1 j :=
        Finset.sum_bij (fun (j : Fin m) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_range.mpr j.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
    ext r
    simp only [Set.mem_range, hpt_prob]
  rw [hkd_eq]
  linarith

/-- **Alternative central limit theorem** (Equation `\label{eq:alt-clt}`): along any sequence
$(n_k, d_k)$ with $n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$, the shifted standardized score
$S_{n_k, d_k}^{a_{d_k} b_{d_k}} - \sqrt{I_{0, d_k}(a_{d_k}, b_{d_k}) / n_k}$ converges in
distribution under $Q_{n_k, d_k}$ to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_canonicalStdScore_sub_alt
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k))
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
      (fun _ ↦ ⊤) _ _ _ _
      (fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1 -
        canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
      atTop id
      (fun k ↦ altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
      (fun k ↦ isProbabilityMeasure_altHistMeasure
        (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
      (gaussianReal 0 1) inferInstance := by
  let _ : ∀ k, MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) :=
    fun _ ↦ ⊤
  let _ : ∀ k, IsProbabilityMeasure
      (altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)) :=
    fun k ↦ isProbabilityMeasure_altHistMeasure
      (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero
    (fun k ↦ (measurable_of_finite _).aemeasurable)
    ⟨aemeasurable_id, Measure.map_id⟩]
  obtain ⟨hn_top, _⟩ :=
    tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq hW hpos a b n d hnI
  have hchi_le : ∀ k, pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) ≤
      (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ :=
    fun k ↦ (pairwiseChiSq_le_of_isLDP (hW (d k)) (hpos (d k)) (a (d k)) (b (d k))).2
  have hnm1I :
      Tendsto (fun k ↦ ((n k : ℝ) - 1) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
        atTop atTop := by
    let B₀ : ℝ := (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hnI (B + B₀)
    refine ⟨K, fun k hk ↦ ?_⟩
    linarith [hK k hk, hchi_le k]
  have hnm1_top : Tendsto (fun k ↦ (n k : ℝ) - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hn_top (B + 1)
      exact ⟨K, fun k hk ↦ by linarith [hK k hk]⟩
  have hrhs_zero :
      Tendsto (fun k ↦
        berryEsseenConst * (Real.exp ε₀ - 1) /
            √(((n k : ℝ) - 1) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) +
          1 / ((n k : ℝ) - 1) +
          √(2 / Real.pi) * (2 * (Real.exp ε₀ - 1) /
            √((n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ berryEsseenConst * (Real.exp ε₀ - 1) /
        √(((n k : ℝ) - 1) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_of_tendsto_atTop hnm1I)
    have h2 : Tendsto (fun k ↦ 1 / ((n k : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnm1_top
    have h3 : Tendsto (fun k ↦ √(2 / Real.pi) * (2 * (Real.exp ε₀ - 1) /
        √((n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_of_tendsto_atTop hnI)).const_mul _
    simpa using (h1.add h2).add h3
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦
      Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact abs_nonneg _))
    ?_ hrhs_zero
  filter_upwards [hnI.eventually (eventually_gt_atTop (0 : ℝ)),
    hn_top.eventually (eventually_ge_atTop (2 : ℝ))] with k hk hn2_r
  have hn2 : 2 ≤ n k := by exact_mod_cast hn2_r
  have hchi_pos : 0 < pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) :=
    pos_of_mul_pos_right hk (Nat.cast_nonneg _)
  simpa only [kolmogorovDistToStdNormal_def, stdNormalCdf_def] using
    kolmogorovDistToStdNormal_canonicalStdScore_sub_alt_le
      (hW (d k)) (hpos (d k)) (a (d k)) (b (d k)) hn2 hchi_pos (i₀ k)

end ScoreCLT

end Papers.arxiv_2603_18080
