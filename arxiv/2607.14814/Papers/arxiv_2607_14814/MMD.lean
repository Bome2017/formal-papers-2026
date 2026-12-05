module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14814.Background
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Statistics.Resampling.PermutationTest

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Maximum Mean Discrepancy (MMD) Two-Sample Tests: Theoretical Threshold and Permutation Tests

This module formalizes Section 4.2, Section 4.2.1, Section 4.2.2 (Permutation test), and
Appendix A.8 of Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley, and Patrick
Pamphile, *"Post Hoc Inference for Component Attribution in Multivariate Change-Point Detection"*
(`arXiv:2607.14814v1`).

All results are proved from first principles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using the canonical Kolmogorov RKHS realization
(`Matrix.PosSemidef.KolmogorovSpace`, `Matrix.PosSemidef.kernelMeanEmbedding`), McDiarmid's
bounded-differences inequality (`ProbabilityTheory.HasBoundedDifferences`), and finite-sample
group-invariant randomization theory (`ProbabilityTheory.randomizationPValue`,
`ProbabilityTheory.monteCarloPValue`).

## Main declarations

- `Papers.arxiv_2607_14814.mmd`, `Papers.arxiv_2607_14814.mmdSq`,
  `Papers.arxiv_2607_14814.mmdSq_eq_double_integral`,
  `Papers.arxiv_2607_14814.mmd_eq_zero_iff_of_universal`: population Maximum Mean Discrepancy
  `\mathrm{MMD}(P, Q) = \|\mu_P - \mu_Q\|_{\mathcal{H}}`, double-integral representation, and
  separation of finite Borel measures for continuous universal kernels.
- `Papers.arxiv_2607_14814.empMeanEmbedding`, `Papers.arxiv_2607_14814.empMMDSq`,
  `Papers.arxiv_2607_14814.empMMD`, `Papers.arxiv_2607_14814.empMMDSq_eq_double_sum`,
  `Papers.arxiv_2607_14814.measurable_empMMDSq`, `Papers.arxiv_2607_14814.measurable_empMMD`:
  empirical kernel mean embedding `\mathcal{B}(S)`, biased empirical estimator
  `\mathrm{MMD}_b^2(S_1, S_2)` and `\mathrm{MMD}_b(S_1, S_2)`, double-sum kernel expansion, and
  measurability without separability of the RKHS.
- `Papers.arxiv_2607_14814.empMMDOn`, `Papers.arxiv_2607_14814.empMMDSqOn`,
  `Papers.arxiv_2607_14814.hasBoundedDifferences_empMMDOn`,
  `Papers.arxiv_2607_14814.integral_empMMDSqOn_pi`,
  `Papers.arxiv_2607_14814.integral_empMMDOn_pi_le`,
  `Papers.arxiv_2607_14814.mmd_null_tail_le_pi`,
  `Papers.arxiv_2607_14814.mmd_gretton_tail_le`: bounded differences, exact null expectation
  identity and upper bound, and Gretton et al. (2012) exponential concentration tail under the
  local null hypothesis.
- `Papers.arxiv_2607_14814.mmdThreshold`, `Papers.arxiv_2607_14814.mmdThresholdTest`,
  `Papers.arxiv_2607_14814.isLevelTwoSampleTest_mmdThresholdTest`: theoretical-threshold MMD
  two-sample test and its finite-sample level-`\alpha_1` guarantee.
- `Papers.arxiv_2607_14814.pooledIndex`, `Papers.arxiv_2607_14814.pooledSample`,
  `Papers.arxiv_2607_14814.pooledEquiv`, `Papers.arxiv_2607_14814.empMMDFin`,
  `Papers.arxiv_2607_14814.mmdExactPermPValue`, `Papers.arxiv_2607_14814.mmdExactPermTest`,
  `Papers.arxiv_2607_14814.isLevelTwoSampleTest_mmdExactPermTest`: exact permutation MMD
  `p`-value and two-sample test with exact finite-sample level control.
- `Papers.arxiv_2607_14814.mmdMonteCarloPValue`,
  `Papers.arxiv_2607_14814.mmdMonteCarloPermTest`,
  `Papers.arxiv_2607_14814.mmdMonteCarloPermTest_level_le`: `+1`-adjusted Monte Carlo
  permutation MMD `p`-value and test with exact finite-sample level `\le \alpha_1` under
  `B` independent uniform random permutations.

## Source correspondence

- `04_experiments.tex`:
  - : `mmd`, `mmdSq`, `mmdSq_eq_double_integral`,
    `mmd_eq_zero_iff_of_universal`, `empMeanEmbedding`, `empMMDSq`, `empMMD`,
    `empMMDSq_eq_sub_inner`, `empMMDSq_eq_double_sum`.
  - : `mmdThreshold`, `mmdThresholdTest`,
    `isLevelTwoSampleTest_mmdThresholdTest`.
  - Section 4.2.2 (Permutation test): `empMMDFin`, `mmdExactPermPValue`, `mmdExactPermTest`,
    `isLevelTwoSampleTest_mmdExactPermTest`, `mmdMonteCarloPValue`, `mmdMonteCarloPermTest`,
    `mmdMonteCarloPermTest_level_le`.
- `06_proof.tex`:
  - : `hasBoundedDifferences_empMMDOn`, `integral_empMMDSqOn_pi`,
    `integral_empMMDOn_pi_le`, `mmd_null_tail_le_pi`, `mmd_gretton_tail_le`,
    `isLevelTwoSampleTest_mmdThresholdTest`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2607_14814

/-! ### Private Algebraic and Measurability Helpers -/

private lemma inner_avg_kolmogorovFeature {ZSpace α β : Type*} {k : ZSpace → ZSpace → ℝ}
    (hk : Matrix.PosSemidef k) (A : Finset α) (B : Finset β) (a b : ℝ)
    (u : α → ZSpace) (v : β → ZSpace) :
    ⟪a⁻¹ • ∑ i ∈ A, hk.kolmogorovFeature (u i), b⁻¹ • ∑ j ∈ B, hk.kolmogorovFeature (v j)⟫_ℝ =
      (a * b)⁻¹ * ∑ i ∈ A, ∑ j ∈ B, k (u i) (v j) := by
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum, hk.inner_kolmogorovFeature]
  rw [mul_inv_rev]; ring

private lemma norm_sub_avg_kolmogorovFeature_sq {ZSpace α β : Type*} {k : ZSpace → ZSpace → ℝ}
    (hk : Matrix.PosSemidef k) (A : Finset α) (B : Finset β) (a b : ℝ)
    (u : α → ZSpace) (v : β → ZSpace) :
    ‖a⁻¹ • ∑ i ∈ A, hk.kolmogorovFeature (u i) - b⁻¹ • ∑ j ∈ B, hk.kolmogorovFeature (v j)‖ ^ 2 =
      (a ^ 2)⁻¹ * (∑ i ∈ A, ∑ j ∈ A, k (u i) (u j)) +
      (b ^ 2)⁻¹ * (∑ i ∈ B, ∑ j ∈ B, k (v i) (v j)) -
      2 * (a * b)⁻¹ * (∑ i ∈ A, ∑ j ∈ B, k (u i) (v j)) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_avg_kolmogorovFeature, inner_avg_kolmogorovFeature, inner_avg_kolmogorovFeature, sq, sq]
  ring

private lemma measurable_kernel_eval_pair {ι ZSpace : Type*} [MeasurableSpace ZSpace]
    {k : ZSpace → ZSpace → ℝ} (hk_meas : Measurable (Function.uncurry k)) (a b : ι) :
    Measurable (fun x : ι → ZSpace ↦ k (x a) (x b)) := by
  have hp : Measurable (fun x : ι → ZSpace ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact hk_meas.comp hp

private lemma measurable_double_sum_kernel {ι α β ZSpace : Type*} [MeasurableSpace ZSpace]
    {k : ZSpace → ZSpace → ℝ} (hk_meas : Measurable (Function.uncurry k))
    (A : Finset α) (B : Finset β) (f : α → ι) (g : β → ι) :
    Measurable (fun x : ι → ZSpace ↦ ∑ i ∈ A, ∑ j ∈ B, k (x (f i)) (x (g j))) :=
  Finset.measurable_sum A fun i _ ↦ Finset.measurable_sum B fun j _ ↦
    measurable_kernel_eval_pair hk_meas (f i) (g j)

private lemma set_ite_nonempty_eq_empty {α : Type*} {S₁ S₂ : Finset ℤ}
    (hne : ¬ (S₁.Nonempty ∧ S₂.Nonempty)) (P : α → Prop) [DecidablePred P] :
    {x : α | (if S₁.Nonempty ∧ S₂.Nonempty ∧ P x then (1 : ℕ) else 0) = 1} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [ite_eq_right_iff.2 fun h ↦ absurd ⟨h.1, h.2.1⟩ hne]
  exact zero_ne_one

/-! ### 1. Population Maximum Mean Discrepancy -/

section PopulationMMD

variable {ZSpace : Type*} [MeasurableSpace ZSpace] {k : ZSpace → ZSpace → ℝ}

/-- Population Maximum Mean Discrepancy `\mathrm{MMD}(P, Q) := \|\mu_P - \mu_Q\|_{\mathcal{H}}`
in the canonical Kolmogorov RKHS of a real positive semidefinite kernel `k`. -/
noncomputable def mmd (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) : ℝ :=
  ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖

/-- Definitional equation for `mmd`. -/
theorem mmd_def (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) :
    mmd hk P Q = ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ := rfl

/-- Squared population Maximum Mean Discrepancy `\mathrm{MMD}^2(P, Q) := \mathrm{MMD}(P, Q)^2`. -/
noncomputable def mmdSq (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) : ℝ :=
  mmd hk P Q ^ 2

/-- Definitional equation for `mmdSq`. -/
theorem mmdSq_def (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) :
    mmdSq hk P Q = mmd hk P Q ^ 2 := rfl

/-- Population MMD is nonnegative. -/
theorem mmd_nonneg (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) : 0 ≤ mmd hk P Q :=
  norm_nonneg _

/-- Squared population MMD is nonnegative. -/
theorem mmdSq_nonneg (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) : 0 ≤ mmdSq hk P Q :=
  sq_nonneg _

/-- Population MMD between a measure and itself vanishes. -/
@[simp, grind =]
theorem mmd_self (hk : Matrix.PosSemidef k) (P : Measure ZSpace) : mmd hk P P = 0 := by
  rw [mmd_def, sub_self, norm_zero]

/-- Squared population MMD between a measure and itself vanishes. -/
@[simp, grind =]
theorem mmdSq_self (hk : Matrix.PosSemidef k) (P : Measure ZSpace) : mmdSq hk P P = 0 := by
  rw [mmdSq_def, mmd_self, sq, mul_zero]

/-- Symmetry of population MMD: `\mathrm{MMD}(P, Q) = \mathrm{MMD}(Q, P)`. -/
theorem mmd_comm (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) :
    mmd hk P Q = mmd hk Q P := by
  rw [mmd_def, mmd_def, norm_sub_rev]

/-- Triangle inequality for population MMD. -/
theorem mmd_triangle (hk : Matrix.PosSemidef k) (P Q R : Measure ZSpace) :
    mmd hk P R ≤ mmd hk P Q + mmd hk Q R :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Population MMD equals the square root of squared population MMD. -/
theorem mmd_eq_sqrt_mmdSq (hk : Matrix.PosSemidef k) (P Q : Measure ZSpace) :
    mmd hk P Q = √(mmdSq hk P Q) := by
  rw [mmdSq_def, Real.sqrt_sq (mmd_nonneg hk P Q)]

/-- Double-integral expansion of squared population MMD when the canonical feature map is
integrable for `P` and `Q`. -/
theorem mmdSq_eq_double_integral (hk : Matrix.PosSemidef k) {P Q : Measure ZSpace}
    (hP : Integrable hk.kolmogorovFeature P) (hQ : Integrable hk.kolmogorovFeature Q) :
    mmdSq hk P Q =
      ∫ y, ∫ x, k x y ∂P ∂P - 2 * ∫ y, ∫ x, k x y ∂P ∂Q + ∫ y, ∫ x, k x y ∂Q ∂Q :=
  hk.norm_kernelMeanEmbedding_sub_sq hP hQ

/-- For a jointly continuous universal positive semidefinite kernel on a compact space with outer
approximation by closed sets, population MMD separates finite Borel measures. -/
theorem mmd_eq_zero_iff_of_universal [TopologicalSpace ZSpace] [CompactSpace ZSpace]
    [BorelSpace ZSpace] [HasOuterApproxClosed ZSpace]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (hku : TauCeti.IsUniversalKernel k) {P Q : Measure ZSpace}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mmd hk P Q = 0 ↔ P = Q := by
  rw [mmd_def, norm_eq_zero, sub_eq_zero, hk.kernelMeanEmbedding_inj hkc hku]

end PopulationMMD

/-! ### 2. Empirical Kernel Mean Embedding and Biased Empirical MMD -/

section EmpiricalMMD

variable {ZSpace : Type*} {k : ZSpace → ZSpace → ℝ}

/-- Empirical kernel mean embedding `\mathcal{B}(S) := |S|^{-1} \sum_{i \in S} \varphi(z_i)`. -/
noncomputable def empMeanEmbedding (hk : Matrix.PosSemidef k) (S : Finset ℤ)
    (z : ℤ → ZSpace) : hk.KolmogorovSpace :=
  ((S.card : ℝ)⁻¹) • ∑ i ∈ S, hk.kolmogorovFeature (z i)

/-- Definitional equation for `empMeanEmbedding`. -/
theorem empMeanEmbedding_def (hk : Matrix.PosSemidef k) (S : Finset ℤ) (z : ℤ → ZSpace) :
    empMeanEmbedding hk S z = ((S.card : ℝ)⁻¹) • ∑ i ∈ S, hk.kolmogorovFeature (z i) := rfl

/-- The empirical kernel mean embedding of the empty segment is `0`. -/
@[simp, grind =]
theorem empMeanEmbedding_empty (hk : Matrix.PosSemidef k) (z : ℤ → ZSpace) :
    empMeanEmbedding hk ∅ z = 0 := by simp [empMeanEmbedding_def]

/-- Squared biased empirical MMD
`\mathrm{MMD}_b^2(S_1, S_2) := \|\mathcal{B}(S_1) - \mathcal{B}(S_2)\|_{\mathcal{H}}^2`. -/
noncomputable def empMMDSq (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : ℝ :=
  ‖empMeanEmbedding hk S₁ z - empMeanEmbedding hk S₂ z‖ ^ 2

/-- Definitional equation for `empMMDSq`. -/
theorem empMMDSq_def (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMDSq hk S₁ S₂ z = ‖empMeanEmbedding hk S₁ z - empMeanEmbedding hk S₂ z‖ ^ 2 := rfl

/-- Biased empirical MMD
`\mathrm{MMD}_b(S_1, S_2) := \|\mathcal{B}(S_1) - \mathcal{B}(S_2)\|_{\mathcal{H}}`. -/
noncomputable def empMMD (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : ℝ :=
  ‖empMeanEmbedding hk S₁ z - empMeanEmbedding hk S₂ z‖

/-- Definitional equation for `empMMD`. -/
theorem empMMD_def (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMD hk S₁ S₂ z = ‖empMeanEmbedding hk S₁ z - empMeanEmbedding hk S₂ z‖ := rfl

/-- Biased empirical MMD is nonnegative. -/
theorem empMMD_nonneg (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    0 ≤ empMMD hk S₁ S₂ z := norm_nonneg _

/-- Squaring `empMMD` yields `empMMDSq`. -/
@[simp, grind =]
theorem empMMD_sq_eq_empMMDSq (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMD hk S₁ S₂ z ^ 2 = empMMDSq hk S₁ S₂ z := rfl

/-- `empMMD` equals the square root of `empMMDSq`. -/
theorem empMMD_eq_sqrt_empMMDSq (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMD hk S₁ S₂ z = √(empMMDSq hk S₁ S₂ z) := by
  rw [← empMMD_sq_eq_empMMDSq, Real.sqrt_sq (empMMD_nonneg hk S₁ S₂ z)]

/-- Symmetry of biased empirical MMD. -/
theorem empMMD_comm (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMD hk S₁ S₂ z = empMMD hk S₂ S₁ z := by
  rw [empMMD_def, empMMD_def, norm_sub_rev]

/-- Inner product of two empirical mean embeddings as a normalized double kernel sum. -/
theorem inner_empMeanEmbedding (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    ⟪empMeanEmbedding hk S₁ z, empMeanEmbedding hk S₂ z⟫_ℝ =
      ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * ∑ i ∈ S₁, ∑ j ∈ S₂, k (z i) (z j) :=
  inner_avg_kolmogorovFeature hk S₁ S₂ (S₁.card : ℝ) (S₂.card : ℝ) z z

/-- Polarization identity `\mathrm{MMD}_b^2(S_1, S_2) = \|\mathcal{B}(S_1)\|^2 +
\|\mathcal{B}(S_2)\|^2 - 2\langle\mathcal{B}(S_1), \mathcal{B}(S_2)\rangle`. -/
theorem empMMDSq_eq_sub_inner (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMDSq hk S₁ S₂ z =
      ‖empMeanEmbedding hk S₁ z‖ ^ 2 + ‖empMeanEmbedding hk S₂ z‖ ^ 2 -
        2 * ⟪empMeanEmbedding hk S₁ z, empMeanEmbedding hk S₂ z⟫_ℝ := by
  rw [empMMDSq_def, norm_sub_sq_real]; ring

/-- Double-sum kernel expansion of squared biased empirical MMD. -/
theorem empMMDSq_eq_double_sum (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMDSq hk S₁ S₂ z =
      ((S₁.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S₁, ∑ j ∈ S₁, k (z i) (z j)) +
      ((S₂.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S₂, ∑ j ∈ S₂, k (z i) (z j)) -
      2 * ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * (∑ i ∈ S₁, ∑ j ∈ S₂, k (z i) (z j)) :=
  norm_sub_avg_kolmogorovFeature_sq hk S₁ S₂ (S₁.card : ℝ) (S₂.card : ℝ) z z

/-- Locality of `empMeanEmbedding`: it depends on `z` only through `S`. -/
theorem empMeanEmbedding_congr_on (hk : Matrix.PosSemidef k) {S : Finset ℤ}
    {z₁ z₂ : ℤ → ZSpace} (hz : ∀ i ∈ S, z₁ i = z₂ i) :
    empMeanEmbedding hk S z₁ = empMeanEmbedding hk S z₂ := by
  rw [empMeanEmbedding_def, empMeanEmbedding_def]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ congrArg hk.kolmogorovFeature (hz i hi))

/-- Locality of `empMMD`: it depends on `z` only through `S₁ ∪ S₂`. -/
theorem empMMD_congr_on (hk : Matrix.PosSemidef k) {S₁ S₂ : Finset ℤ}
    {z₁ z₂ : ℤ → ZSpace} (hz : ∀ i ∈ S₁ ∪ S₂, z₁ i = z₂ i) :
    empMMD hk S₁ S₂ z₁ = empMMD hk S₁ S₂ z₂ := by
  rw [empMMD_def, empMMD_def,
    empMeanEmbedding_congr_on hk fun i hi ↦ hz i (Finset.mem_union_left S₂ hi),
    empMeanEmbedding_congr_on hk fun i hi ↦ hz i (Finset.mem_union_right S₁ hi)]

/-- Measurability of `empMMDSq hk S₁ S₂` on `ℤ → ZSpace` assuming only joint measurability of
`k` (without separability of `hk.KolmogorovSpace`). -/
theorem measurable_empMMDSq [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (S₁ S₂ : Finset ℤ) :
    Measurable (empMMDSq hk S₁ S₂) := by
  rw [show empMMDSq hk S₁ S₂ = fun z ↦
      ((S₁.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S₁, ∑ j ∈ S₁, k (z i) (z j)) +
      ((S₂.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S₂, ∑ j ∈ S₂, k (z i) (z j)) -
      2 * ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * (∑ i ∈ S₁, ∑ j ∈ S₂, k (z i) (z j))
    from funext (empMMDSq_eq_double_sum hk S₁ S₂)]
  exact (((measurable_double_sum_kernel hk_meas S₁ S₁ id id).const_mul _).add
      ((measurable_double_sum_kernel hk_meas S₂ S₂ id id).const_mul _)).sub
    ((measurable_double_sum_kernel hk_meas S₁ S₂ id id).const_mul _)

/-- Measurability of `empMMD hk S₁ S₂` on `ℤ → ZSpace` assuming only joint measurability of `k`. -/
theorem measurable_empMMD [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (S₁ S₂ : Finset ℤ) :
    Measurable (empMMD hk S₁ S₂) := by
  rw [show empMMD hk S₁ S₂ = fun z ↦ √(empMMDSq hk S₁ S₂ z)
    from funext (empMMD_eq_sqrt_empMMDSq hk S₁ S₂)]
  exact (measurable_empMMDSq hk hk_meas S₁ S₂).sqrt

end EmpiricalMMD

/-! ### 3. Bounded Differences, Null Expectation, Gretton Tail Bound, and Threshold MMD Test -/

section ThresholdTest

variable {ZSpace : Type*} {k : ZSpace → ZSpace → ℝ}

/-- Empirical kernel mean embedding of `S ⊆ U` evaluated on a restricted sample `x : ↥U → ZSpace`.
-/
noncomputable def empMeanEmbeddingSub (hk : Matrix.PosSemidef k) {S U : Finset ℤ}
    (hSU : S ⊆ U) (x : ↥U → ZSpace) : hk.KolmogorovSpace :=
  ((S.card : ℝ)⁻¹) • ∑ i : ↥S, hk.kolmogorovFeature (x ⟨i.1, hSU i.2⟩)

/-- Definitional equation for `empMeanEmbeddingSub`. -/
theorem empMeanEmbeddingSub_def (hk : Matrix.PosSemidef k) {S U : Finset ℤ}
    (hSU : S ⊆ U) (x : ↥U → ZSpace) :
    empMeanEmbeddingSub hk hSU x =
      ((S.card : ℝ)⁻¹) • ∑ i : ↥S, hk.kolmogorovFeature (x ⟨i.1, hSU i.2⟩) := rfl

private lemma empMeanEmbeddingSub_restrict (hk : Matrix.PosSemidef k) {S U : Finset ℤ}
    (hSU : S ⊆ U) (z : ℤ → ZSpace) :
    empMeanEmbeddingSub hk hSU (fun i : ↥U ↦ z i.1) = empMeanEmbedding hk S z := by
  rw [empMeanEmbeddingSub_def, empMeanEmbedding_def]
  exact congrArg _ (Finset.sum_coe_sort S fun i ↦ hk.kolmogorovFeature (z i))

/-- Squared biased empirical MMD evaluated on a restricted tuple `x : ↥(S₁ ∪ S₂) → ZSpace`. -/
noncomputable def empMMDSqOn (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ)
    (x : ↥(S₁ ∪ S₂) → ZSpace) : ℝ :=
  ‖empMeanEmbeddingSub hk Finset.subset_union_left x -
    empMeanEmbeddingSub hk Finset.subset_union_right x‖ ^ 2

/-- Biased empirical MMD evaluated on a restricted tuple `x : ↥(S₁ ∪ S₂) → ZSpace`. -/
noncomputable def empMMDOn (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ)
    (x : ↥(S₁ ∪ S₂) → ZSpace) : ℝ :=
  ‖empMeanEmbeddingSub hk Finset.subset_union_left x -
    empMeanEmbeddingSub hk Finset.subset_union_right x‖

/-- Definitional equation for `empMMDSqOn`. -/
theorem empMMDSqOn_def (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ)
    (x : ↥(S₁ ∪ S₂) → ZSpace) :
    empMMDSqOn hk S₁ S₂ x = empMMDOn hk S₁ S₂ x ^ 2 := rfl

/-- Definitional equation for `empMMDOn`. -/
theorem empMMDOn_def (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ)
    (x : ↥(S₁ ∪ S₂) → ZSpace) :
    empMMDOn hk S₁ S₂ x =
      ‖empMeanEmbeddingSub hk Finset.subset_union_left x -
        empMeanEmbeddingSub hk Finset.subset_union_right x‖ := rfl

/-- Restricting `z` in `empMMDOn` recovers `empMMD`. -/
@[simp]
theorem empMMDOn_restrict (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMDOn hk S₁ S₂ (fun i : ↥(S₁ ∪ S₂) ↦ z i.1) = empMMD hk S₁ S₂ z := by
  rw [empMMDOn_def, empMMD_def, empMeanEmbeddingSub_restrict, empMeanEmbeddingSub_restrict]

/-- Double-sum kernel expansion of `empMMDSqOn`. -/
theorem empMMDSqOn_eq_double_sum (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ)
    (x : ↥(S₁ ∪ S₂) → ZSpace) :
    empMMDSqOn hk S₁ S₂ x =
      ((S₁.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₁, ∑ j : ↥S₁,
          k (x ⟨i.1, Finset.subset_union_left i.2⟩) (x ⟨j.1, Finset.subset_union_left j.2⟩)) +
      ((S₂.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₂, ∑ j : ↥S₂,
          k (x ⟨i.1, Finset.subset_union_right i.2⟩) (x ⟨j.1, Finset.subset_union_right j.2⟩)) -
      2 * ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * (∑ i : ↥S₁, ∑ j : ↥S₂,
          k (x ⟨i.1, Finset.subset_union_left i.2⟩) (x ⟨j.1, Finset.subset_union_right j.2⟩)) :=
  norm_sub_avg_kolmogorovFeature_sq hk Finset.univ Finset.univ (S₁.card : ℝ) (S₂.card : ℝ)
    (fun i : ↥S₁ ↦ x ⟨i.1, Finset.subset_union_left i.2⟩)
    (fun j : ↥S₂ ↦ x ⟨j.1, Finset.subset_union_right j.2⟩)

/-- Measurability of `empMMDSqOn hk S₁ S₂` on `↥(S₁ ∪ S₂) → ZSpace`. -/
theorem measurable_empMMDSqOn [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (S₁ S₂ : Finset ℤ) :
    Measurable (empMMDSqOn hk S₁ S₂) := by
  let ι₁ : ↥S₁ → ↥(S₁ ∪ S₂) := fun i ↦ ⟨i.1, Finset.subset_union_left i.2⟩
  let ι₂ : ↥S₂ → ↥(S₁ ∪ S₂) := fun j ↦ ⟨j.1, Finset.subset_union_right j.2⟩
  rw [show empMMDSqOn hk S₁ S₂ = fun x ↦
      ((S₁.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₁, ∑ j : ↥S₁, k (x (ι₁ i)) (x (ι₁ j))) +
      ((S₂.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₂, ∑ j : ↥S₂, k (x (ι₂ i)) (x (ι₂ j))) -
      2 * ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * (∑ i : ↥S₁, ∑ j : ↥S₂, k (x (ι₁ i)) (x (ι₂ j)))
    from funext (empMMDSqOn_eq_double_sum hk S₁ S₂)]
  exact (((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ ι₁ ι₁).const_mul _).add
      ((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ ι₂ ι₂).const_mul _)).sub
    ((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ ι₁ ι₂).const_mul _)

/-- Measurability of `empMMDOn hk S₁ S₂` on `↥(S₁ ∪ S₂) → ZSpace`. -/
theorem measurable_empMMDOn [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (S₁ S₂ : Finset ℤ) :
    Measurable (empMMDOn hk S₁ S₂) := by
  rw [show empMMDOn hk S₁ S₂ = fun x ↦ √(empMMDSqOn hk S₁ S₂ x)
    from funext fun x ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact (measurable_empMMDSqOn hk hk_meas S₁ S₂).sqrt

private lemma norm_kolmogorovFeature_le (hk : Matrix.PosSemidef k) {M : ℝ} (hM : 0 ≤ M)
    (hk_diag : ∀ x, k x x ≤ M ^ 2) (x : ZSpace) : ‖hk.kolmogorovFeature x‖ ≤ M := by
  have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 ≤ M ^ 2 := by
    simpa only [hk.norm_kolmogorovFeature_sq, RCLike.re_to_real] using hk_diag x
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hM] using Real.sqrt_le_sqrt hsq

private lemma norm_sub_empMeanEmbeddingSub_le_of_update (hk : Matrix.PosSemidef k)
    {S U : Finset ℤ} (hSU : S ⊆ U) {M : ℝ} (hM : 0 ≤ M) (hk_diag : ∀ x, k x x ≤ M ^ 2)
    {i : ↥U} (hiS : i.1 ∈ S) {x x' : ↥U → ZSpace} (hxx' : ∀ j, j ≠ i → x j = x' j) :
    ‖empMeanEmbeddingSub hk hSU x - empMeanEmbeddingSub hk hSU x'‖ ≤ 2 * M / (S.card : ℝ) := by
  rw [empMeanEmbeddingSub_def, empMeanEmbeddingSub_def, ← smul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j : ↥S, (hk.kolmogorovFeature (x ⟨j.1, hSU j.2⟩) -
          hk.kolmogorovFeature (x' ⟨j.1, hSU j.2⟩)) =
        hk.kolmogorovFeature (x i) - hk.kolmogorovFeature (x' i) := by
    refine Finset.sum_eq_single (⟨i.1, hiS⟩ : ↥S) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro j _ hji
    have hne : (⟨j.1, hSU j.2⟩ : ↥U) ≠ i := fun h ↦ by
      have hval : j.1 = i.1 := congrArg Subtype.val h
      exact hji (Subtype.ext hval)
    rw [hxx' _ hne, sub_self]
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ‖hk.kolmogorovFeature (x i) - hk.kolmogorovFeature (x' i)‖
      ≤ ‖hk.kolmogorovFeature (x i)‖ + ‖hk.kolmogorovFeature (x' i)‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (norm_kolmogorovFeature_le hk hM hk_diag _)
        (norm_kolmogorovFeature_le hk hM hk_diag _)
    _ = 2 * M := by ring

/-- Bounded-differences property of `empMMDOn hk S₁ S₂` on `↥(S₁ ∪ S₂) → ZSpace`: varying a single
coordinate in `S₁` changes `empMMDOn` by at most `2 M / |S₁|`, and varying a coordinate in `S₂`
changes it by at most `2 M / |S₂|`. -/
theorem hasBoundedDifferences_empMMDOn (hk : Matrix.PosSemidef k) {S₁ S₂ : Finset ℤ}
    (hdisj : Disjoint S₁ S₂) {M : ℝ} (hM : 0 ≤ M) (hk_diag : ∀ x, k x x ≤ M ^ 2) :
    HasBoundedDifferences (empMMDOn hk S₁ S₂)
      (fun i : ↥(S₁ ∪ S₂) ↦
        if i.1 ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  by_cases hi₁ : i.1 ∈ S₁
  · have hi₂ : i.1 ∉ S₂ := Finset.disjoint_left.1 hdisj hi₁
    have hright :
        empMeanEmbeddingSub hk Finset.subset_union_right x =
          empMeanEmbeddingSub hk Finset.subset_union_right x' := by
      rw [empMeanEmbeddingSub_def, empMeanEmbeddingSub_def]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hne : (⟨j.1, Finset.subset_union_right j.2⟩ : ↥(S₁ ∪ S₂)) ≠ i := fun h ↦
        hi₂ (congrArg Subtype.val h ▸ j.2)
      rw [hxx' _ hne]
    rw [empMMDOn_def, empMMDOn_def, hright, ite_eq_left_iff.2 fun h ↦ absurd hi₁ h]
    have htri := abs_norm_sub_norm_le
      (empMeanEmbeddingSub hk Finset.subset_union_left x -
        empMeanEmbeddingSub hk Finset.subset_union_right x')
      (empMeanEmbeddingSub hk Finset.subset_union_left x' -
        empMeanEmbeddingSub hk Finset.subset_union_right x')
    rw [sub_sub_sub_cancel_right] at htri
    exact htri.trans (norm_sub_empMeanEmbeddingSub_le_of_update hk Finset.subset_union_left hM
      hk_diag hi₁ hxx')
  · have hi₂ : i.1 ∈ S₂ := (Finset.mem_union.1 i.2).resolve_left hi₁
    have hleft :
        empMeanEmbeddingSub hk Finset.subset_union_left x =
          empMeanEmbeddingSub hk Finset.subset_union_left x' := by
      rw [empMeanEmbeddingSub_def, empMeanEmbeddingSub_def]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hne : (⟨j.1, Finset.subset_union_left j.2⟩ : ↥(S₁ ∪ S₂)) ≠ i := fun h ↦
        hi₁ (congrArg Subtype.val h ▸ j.2)
      rw [hxx' _ hne]
    rw [empMMDOn_def, empMMDOn_def, hleft, ite_eq_right_iff.2 fun h ↦ absurd h hi₁]
    have htri := abs_norm_sub_norm_le
      (empMeanEmbeddingSub hk Finset.subset_union_left x' -
        empMeanEmbeddingSub hk Finset.subset_union_right x)
      (empMeanEmbeddingSub hk Finset.subset_union_left x' -
        empMeanEmbeddingSub hk Finset.subset_union_right x')
    rw [sub_sub_sub_cancel_left] at htri
    exact htri.trans (norm_sub_empMeanEmbeddingSub_le_of_update hk Finset.subset_union_right hM
      hk_diag hi₂ fun j hj ↦ (hxx' j hj).symm)

private lemma sum_sq_mmd_bdd_consts {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (M : ℝ) :
    ∑ i : ↥(S₁ ∪ S₂),
        (if i.1 ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) ^ 2 =
      4 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ)) / ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
  have hn₁ : (S₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₁.card_pos.ne'
  have hn₂ : (S₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₂.card_pos.ne'
  rw [Finset.sum_coe_sort (S₁ ∪ S₂) (fun i ↦
      (if i ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) ^ 2),
    Finset.sum_union hdisj]
  have hs₁ : ∑ i ∈ S₁, (if i ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) ^ 2 =
      (S₁.card : ℝ) * (2 * M / (S₁.card : ℝ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hs₂ : ∑ i ∈ S₂, (if i ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) ^ 2 =
      (S₂.card : ℝ) * (2 * M / (S₂.card : ℝ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.1 hdisj hi]
  rw [hs₁, hs₂]; field_simp [hn₁, hn₂]; ring

private lemma integrable_kernel_pair_pi [MeasurableSpace ZSpace] {ι : Type*} [Fintype ι]
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2) (a b : ι) :
    Integrable (fun x : ι → ZSpace ↦ k (x a) (x b)) (Measure.pi fun _ : ι ↦ P₀) := by
  refine Integrable.of_bound (measurable_kernel_eval_pair hk_meas a b).aestronglyMeasurable (M ^ 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hk_bdd _ _).1]
  exact (hk_bdd _ _).2

private lemma integral_kernel_diag_pi [MeasurableSpace ZSpace] {ι : Type*} [Fintype ι]
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) (a : ι) :
    ∫ x : ι → ZSpace, k (x a) (x a) ∂(Measure.pi fun _ : ι ↦ P₀) = ∫ z, k z z ∂P₀ := by
  have hdiag : Measurable (fun z : ZSpace ↦ k z z) :=
    hk_meas.comp (measurable_id.prodMk measurable_id)
  have hmap := integral_map (μ := Measure.pi fun _ : ι ↦ P₀) (φ := fun x : ι → ZSpace ↦ x a)
    (f := fun z : ZSpace ↦ k z z) (measurable_pi_apply a).aemeasurable hdiag.aestronglyMeasurable
  rw [(MeasureTheory.measurePreserving_eval (fun _ : ι ↦ P₀) a).map_eq] at hmap
  exact hmap.symm

private lemma integral_kernel_offdiag_pi [MeasurableSpace ZSpace] {ι : Type*} [Fintype ι]
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2) {a b : ι} (hab : a ≠ b) :
    ∫ x : ι → ZSpace, k (x a) (x b) ∂(Measure.pi fun _ : ι ↦ P₀) =
      ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀ := by
  classical
  have hint := integrable_kernel_pair_pi (k := k) P₀ hk_meas hk_bdd a b
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : ι ↦ P₀) hab hint]
  have hinner : ∀ z : ι → ZSpace,
      (∫ p : ZSpace × ZSpace,
          k (Function.update (Function.update z a p.1) b p.2 a)
            (Function.update (Function.update z a p.1) b p.2 b) ∂P₀.prod P₀) =
        ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀ := fun z ↦ by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Function.update_of_ne hab, Function.update_self, Function.update_self]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma sum_diag_offdiag {α : Type*} [Fintype α] [DecidableEq α] (D₀ I₀ : ℝ) :
    ∑ i : α, ∑ j : α, (if i = j then D₀ else I₀) =
      (Fintype.card α : ℝ) * D₀ + (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * I₀ := by
  have hrow : ∀ i : α, ∑ j : α, (if i = j then D₀ else I₀) =
      D₀ + ((Fintype.card α : ℝ) - 1) * I₀ := fun i ↦ by
    have hsplit : ∀ j : α, (if i = j then D₀ else I₀) = I₀ + if i = j then D₀ - I₀ else 0 :=
      fun j ↦ by split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Exact null expectation identity for squared biased empirical MMD under i.i.d. sampling from
`P₀`: `\mathbb{E}[\mathrm{MMD}_b^2] = (|S_1|^{-1} + |S_2|^{-1})(\mathbb{E}[k(X, X)] -
\mathbb{E}[k(X, X')])`. -/
theorem integral_empMMDSqOn_pi [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    ∫ x : ↥(S₁ ∪ S₂) → ZSpace, empMMDSqOn hk S₁ S₂ x ∂(Measure.pi fun _ ↦ P₀) =
      (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) *
        ((∫ z, k z z ∂P₀) - ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀) := by
  set π : Measure (↥(S₁ ∪ S₂) → ZSpace) := Measure.pi fun _ ↦ P₀
  set D₀ : ℝ := ∫ z, k z z ∂P₀
  set I₀ : ℝ := ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀
  have hint_pair : ∀ a b : ↥(S₁ ∪ S₂), Integrable (fun x ↦ k (x a) (x b)) π :=
    integrable_kernel_pair_pi P₀ hk_meas hk_bdd
  have hsum_int : ∀ (A B : Finset ℤ) (hA : A ⊆ S₁ ∪ S₂) (hB : B ⊆ S₁ ∪ S₂),
      Integrable (fun x : ↥(S₁ ∪ S₂) → ZSpace ↦
        ∑ i : ↥A, ∑ j : ↥B, k (x ⟨i.1, hA i.2⟩) (x ⟨j.1, hB j.2⟩)) π :=
    fun A B hA hB ↦ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair _ _
  have hsum_eq : ∀ (A B : Finset ℤ) (hA : A ⊆ S₁ ∪ S₂) (hB : B ⊆ S₁ ∪ S₂),
      ∫ x, (∑ i : ↥A, ∑ j : ↥B, k (x ⟨i.1, hA i.2⟩) (x ⟨j.1, hB j.2⟩)) ∂π =
        ∑ i : ↥A, ∑ j : ↥B, ∫ x, k (x ⟨i.1, hA i.2⟩) (x ⟨j.1, hB j.2⟩) ∂π := by
    intro A B hA hB
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair _ _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_pair _ _
  have hdiag_block : ∀ (A : Finset ℤ) (hA : A ⊆ S₁ ∪ S₂),
      ∫ x, (∑ i : ↥A, ∑ j : ↥A, k (x ⟨i.1, hA i.2⟩) (x ⟨j.1, hA j.2⟩)) ∂π =
        (A.card : ℝ) * D₀ + (A.card : ℝ) * ((A.card : ℝ) - 1) * I₀ := by
    intro A hA
    rw [hsum_eq A A hA hA]
    have hterm : ∀ i j : ↥A,
        ∫ x, k (x ⟨i.1, hA i.2⟩) (x ⟨j.1, hA j.2⟩) ∂π = if i = j then D₀ else I₀ := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]
        exact integral_kernel_diag_pi P₀ hk_meas _
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hij]
        have hne : (⟨i.1, hA i.2⟩ : ↥(S₁ ∪ S₂)) ≠ ⟨j.1, hA j.2⟩ := fun h ↦
          hij (Subtype.ext (Subtype.mk.inj h))
        exact integral_kernel_offdiag_pi P₀ hk_meas hk_bdd hne
    simp_rw [hterm]
    simpa only [Fintype.card_coe] using sum_diag_offdiag (α := ↥A) D₀ I₀
  have h12 : ∫ x, (∑ i : ↥S₁, ∑ j : ↥S₂,
      k (x ⟨i.1, Finset.subset_union_left i.2⟩) (x ⟨j.1, Finset.subset_union_right j.2⟩)) ∂π =
      (S₁.card : ℝ) * (S₂.card : ℝ) * I₀ := by
    rw [hsum_eq S₁ S₂ Finset.subset_union_left Finset.subset_union_right]
    have hterm : ∀ (i : ↥S₁) (j : ↥S₂),
        ∫ x, k (x ⟨i.1, Finset.subset_union_left i.2⟩)
            (x ⟨j.1, Finset.subset_union_right j.2⟩) ∂π = I₀ := fun i j ↦ by
      have hne : (⟨i.1, Finset.subset_union_left i.2⟩ : ↥(S₁ ∪ S₂)) ≠
          ⟨j.1, Finset.subset_union_right j.2⟩ := fun h ↦
        Finset.disjoint_left.1 hdisj i.2 (Subtype.mk.inj h ▸ j.2)
      exact integral_kernel_offdiag_pi P₀ hk_meas hk_bdd hne
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hint1 : Integrable (fun x : ↥(S₁ ∪ S₂) → ZSpace ↦ ((S₁.card : ℝ) ^ 2)⁻¹ *
      ∑ i : ↥S₁, ∑ j : ↥S₁, k (x ⟨i.1, Finset.subset_union_left i.2⟩)
        (x ⟨j.1, Finset.subset_union_left j.2⟩)) π :=
    (hsum_int S₁ S₁ Finset.subset_union_left Finset.subset_union_left).const_mul _
  have hint2 : Integrable (fun x : ↥(S₁ ∪ S₂) → ZSpace ↦ ((S₂.card : ℝ) ^ 2)⁻¹ *
      ∑ i : ↥S₂, ∑ j : ↥S₂, k (x ⟨i.1, Finset.subset_union_right i.2⟩)
        (x ⟨j.1, Finset.subset_union_right j.2⟩)) π :=
    (hsum_int S₂ S₂ Finset.subset_union_right Finset.subset_union_right).const_mul _
  have hint12 : Integrable (fun x : ↥(S₁ ∪ S₂) → ZSpace ↦ 2 * ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ *
      ∑ i : ↥S₁, ∑ j : ↥S₂, k (x ⟨i.1, Finset.subset_union_left i.2⟩)
        (x ⟨j.1, Finset.subset_union_right j.2⟩)) π :=
    (hsum_int S₁ S₂ Finset.subset_union_left Finset.subset_union_right).const_mul _
  have hint_add : Integrable (fun x : ↥(S₁ ∪ S₂) → ZSpace ↦
      ((S₁.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₁, ∑ j : ↥S₁,
          k (x ⟨i.1, Finset.subset_union_left i.2⟩) (x ⟨j.1, Finset.subset_union_left j.2⟩)) +
      ((S₂.card : ℝ) ^ 2)⁻¹ * (∑ i : ↥S₂, ∑ j : ↥S₂,
          k (x ⟨i.1, Finset.subset_union_right i.2⟩) (x ⟨j.1, Finset.subset_union_right j.2⟩))) π :=
    hint1.add hint2
  simp_rw [empMMDSqOn_eq_double_sum]
  rw [integral_sub hint_add hint12, integral_add hint1 hint2, integral_const_mul,
    integral_const_mul, integral_const_mul, hdiag_block S₁ Finset.subset_union_left,
    hdiag_block S₂ Finset.subset_union_right, h12]
  have hn₁ : (S₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₁.card_pos.ne'
  have hn₂ : (S₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₂.card_pos.ne'
  field_simp [hn₁, hn₂]; ring

/-- Null expectation bound for squared biased empirical MMD under `0 ≤ k ≤ M^2`:
`\mathbb{E}[\mathrm{MMD}_b^2] \le M^2 / |S_1| + M^2 / |S_2|`. -/
theorem integral_empMMDSqOn_pi_le [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    ∫ x : ↥(S₁ ∪ S₂) → ZSpace, empMMDSqOn hk S₁ S₂ x ∂(Measure.pi fun _ ↦ P₀) ≤
      M ^ 2 / (S₁.card : ℝ) + M ^ 2 / (S₂.card : ℝ) := by
  rw [integral_empMMDSqOn_pi hk P₀ hk_meas hk_bdd hdisj hS₁ hS₂]
  have hdiag_meas : Measurable (fun z : ZSpace ↦ k z z) :=
    hk_meas.comp (measurable_id.prodMk measurable_id)
  have hdiag_int : Integrable (fun z : ZSpace ↦ k z z) P₀ := by
    refine Integrable.of_bound hdiag_meas.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk_bdd z z).1]; exact (hk_bdd z z).2
  have hD : ∫ z, k z z ∂P₀ ≤ M ^ 2 :=
    (integral_mono hdiag_int (integrable_const (M ^ 2)) fun z ↦ (hk_bdd z z).2).trans_eq (by simp)
  have hI : 0 ≤ ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀ :=
    integral_nonneg fun p ↦ (hk_bdd p.1 p.2).1
  have hcoeff : 0 ≤ 1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ) := by positivity
  calc
    (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) *
        ((∫ z, k z z ∂P₀) - ∫ p : ZSpace × ZSpace, k p.1 p.2 ∂P₀.prod P₀)
      ≤ (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * M ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff
    _ = M ^ 2 / (S₁.card : ℝ) + M ^ 2 / (S₂.card : ℝ) := by ring

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hexp : ∀ x, (f x - c) ^ 2 = f x ^ 2 - (2 * c) * f x + c ^ 2 := fun x ↦ by ring
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - (2 * c) * f x) μ :=
    hf2.sub (hf1.const_mul (2 * c))
  simp_rw [hexp] at h0
  rw [integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h0
  linarith

/-- Null expectation bound for biased empirical MMD under `0 ≤ k ≤ M^2`:
`\mathbb{E}[\mathrm{MMD}_b] \le \sqrt{M^2 / |S_1|} + \sqrt{M^2 / |S_2|}`. -/
theorem integral_empMMDOn_pi_le [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ} (hM : 0 ≤ M)
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    ∫ x : ↥(S₁ ∪ S₂) → ZSpace, empMMDOn hk S₁ S₂ x ∂(Measure.pi fun _ ↦ P₀) ≤
      √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)) := by
  set π : Measure (↥(S₁ ∪ S₂) → ZSpace) := Measure.pi fun _ ↦ P₀
  have hbd := hasBoundedDifferences_empMMDOn hk hdisj hM fun x ↦ (hk_bdd x x).2
  have hmeas := measurable_empMMDOn hk hk_meas S₁ S₂
  have hf1 : Integrable (empMMDOn hk S₁ S₂) π := hbd.integrable (fun _ ↦ P₀) hmeas
  have hf2 : Integrable (fun x ↦ empMMDOn hk S₁ S₂ x ^ 2) π :=
    (hbd.memLp (fun _ ↦ P₀) hmeas 2).integrable_sq
  have hsq : (∫ x, empMMDOn hk S₁ S₂ x ∂π) ^ 2 ≤
      M ^ 2 / (S₁.card : ℝ) + M ^ 2 / (S₂.card : ℝ) :=
    (sq_integral_le_integral_sq π hf1 hf2).trans
      (integral_empMMDSqOn_pi_le hk P₀ hk_meas hk_bdd hdisj hS₁ hS₂)
  have hint_nonneg : 0 ≤ ∫ x, empMMDOn hk S₁ S₂ x ∂π :=
    integral_nonneg fun x ↦ norm_nonneg _
  have hsqrt_le : ∫ x, empMMDOn hk S₁ S₂ x ∂π ≤
      √(M ^ 2 / (S₁.card : ℝ) + M ^ 2 / (S₂.card : ℝ)) := by
    simpa only [Real.sqrt_sq hint_nonneg] using Real.sqrt_le_sqrt hsq
  refine hsqrt_le.trans ?_
  have ha : 0 ≤ M ^ 2 / (S₁.card : ℝ) := by positivity
  have hb : 0 ≤ M ^ 2 / (S₂.card : ℝ) := by positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)))]
  refine Real.sqrt_le_sqrt ?_
  have hcross : 0 ≤ 2 * √(M ^ 2 / (S₁.card : ℝ)) * √(M ^ 2 / (S₂.card : ℝ)) := by positivity
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma mcdiarmid_exponent_eq {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (M ε : ℝ) :
    -2 * ε ^ 2 / (∑ i : ↥(S₁ ∪ S₂),
        (if i.1 ∈ S₁ then 2 * M / (S₁.card : ℝ) else 2 * M / (S₂.card : ℝ)) ^ 2) =
      -ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
        (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ))) := by
  rw [sum_sq_mmd_bdd_consts hdisj hS₁ hS₂ M]
  by_cases hM : M = 0
  · simp [hM]
  · have hn₁ : (S₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₁.card_pos.ne'
    have hn₂ : (S₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₂.card_pos.ne'
    have hsum : (S₁.card : ℝ) + (S₂.card : ℝ) ≠ 0 := by positivity
    field_simp [hM, hn₁, hn₂, hsum]; ring

/-- Sharp one-sided exponential concentration inequality for biased empirical MMD under an i.i.d.
product law: for `ε ≥ 0`,
`P(\mathrm{MMD}_b \ge \sqrt{M^2/|S_1|} + \sqrt{M^2/|S_2|} + \varepsilon) \le
\exp(-\varepsilon^2 |S_1||S_2| / (2 M^2 (|S_1| + |S_2|)))`. -/
theorem mmd_null_tail_le_pi [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ} (hM : 0 ≤ M)
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ↥(S₁ ∪ S₂) ↦ P₀).real
        {x | √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)) + ε ≤ empMMDOn hk S₁ S₂ x} ≤
      Real.exp (-ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
        (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ)))) := by
  set π : Measure (↥(S₁ ∪ S₂) → ZSpace) := Measure.pi fun _ ↦ P₀
  have hbd := hasBoundedDifferences_empMMDOn hk hdisj hM fun x ↦ (hk_bdd x x).2
  have hmeas := measurable_empMMDOn hk hk_meas S₁ S₂
  have hmean := integral_empMMDOn_pi_le hk P₀ hk_meas hM hk_bdd hdisj hS₁ hS₂
  have hsub :
      {x : ↥(S₁ ∪ S₂) → ZSpace |
          √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)) + ε ≤ empMMDOn hk S₁ S₂ x} ⊆
        {x : ↥(S₁ ∪ S₂) → ZSpace |
          ε ≤ empMMDOn hk S₁ S₂ x - ∫ y, empMMDOn hk S₁ S₂ y ∂π} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  have htail := hbd.measureReal_sub_integral_ge_le (fun _ ↦ P₀) hmeas hε
  rw [mcdiarmid_exponent_eq hdisj hS₁ hS₂ M ε] at htail
  exact (measureReal_mono hsub).trans htail

/-- Product-law Gretton et al. exponential tail bound for biased empirical MMD under `H_0`. -/
theorem mmd_gretton_tail_le_pi [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (hk_meas : Measurable (Function.uncurry k)) {M : ℝ} (hM : 0 ≤ M)
    (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ↥(S₁ ∪ S₂) ↦ P₀).real
        {x | 2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε <
          empMMDOn hk S₁ S₂ x} ≤
      2 * Real.exp (-ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
        (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ)))) := by
  have hsub :
      {x : ↥(S₁ ∪ S₂) → ZSpace |
          2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε <
            empMMDOn hk S₁ S₂ x} ⊆
        {x : ↥(S₁ ∪ S₂) → ZSpace |
          √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)) + ε ≤ empMMDOn hk S₁ S₂ x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hnonneg : 0 ≤ √(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ)) := by positivity
    linarith
  have h1 := (measureReal_mono hsub).trans
    (mmd_null_tail_le_pi hk P₀ hk_meas hM hk_bdd hdisj hS₁ hS₂ hε)
  linarith [Real.exp_nonneg (-ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
    (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ))))]

/-- Gretton et al. exponential concentration inequality under the local null hypothesis: when
`(Z_i)_{i \in S_1 \cup S_2}` are i.i.d. with law `P₀` and `0 \le k \le M^2`, for every `ε ≥ 0`,
`P(\mathrm{MMD}_b((Z_i)_{i \in S_1}, (Z_i)_{i \in S_2}) >
  2 (\sqrt{M^2/|S_1|} + \sqrt{M^2/|S_2|}) + \varepsilon) \le
  2 \exp(-\varepsilon^2 |S_1||S_2| / (2 M^2 (|S_1| + |S_2|)))`. -/
theorem mmd_gretton_tail_le {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ZSpace]
    (hk : Matrix.PosSemidef k) (hk_meas : Measurable (Function.uncurry k))
    {M : ℝ} (hM : 0 ≤ M) (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2)
    {ν : Measure Ω}
    (Z : ℤ → Ω → ZSpace) (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hZ_meas : ∀ i ∈ S₁ ∪ S₂, Measurable (Z i))
    (hZ_indep : iIndepFun (fun i : ↥(S₁ ∪ S₂) ↦ Z i.1) ν)
    (hZ_law : ∀ i ∈ S₁ ∪ S₂, Measure.map (Z i) ν = P₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ν.real {ω | 2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε <
        empMMD hk S₁ S₂ (fun i ↦ Z i ω)} ≤
      2 * Real.exp (-ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
        (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ)))) := by
  let f : Ω → ↥(S₁ ∪ S₂) → ZSpace := fun ω i ↦ Z i.1 ω
  have hf_meas : Measurable f := measurable_pi_iff.2 fun i ↦ hZ_meas i.1 i.2
  have hf_map : ν.map f = Measure.pi (fun _ : ↥(S₁ ∪ S₂) ↦ P₀) := by
    refine (hZ_indep.map_fun_eq_pi_map fun i : ↥(S₁ ∪ S₂) ↦
      (hZ_meas i.1 i.2).aemeasurable).trans ?_
    congr 1; funext i; exact hZ_law i.1 i.2
  let E : Set (↥(S₁ ∪ S₂) → ZSpace) :=
    {x | 2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε < empMMDOn hk S₁ S₂ x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_empMMDOn hk hk_meas S₁ S₂)
  have hpre : {ω | 2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε <
      empMMD hk S₁ S₂ (fun i ↦ Z i ω)} = f ⁻¹' E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, f]
    rw [empMMDOn_restrict hk S₁ S₂ (fun i ↦ Z i ω)]
  rw [hpre, Measure.real, ← Measure.map_apply hf_meas hE, hf_map, ← Measure.real]
  exact mmd_gretton_tail_le_pi hk P₀ hk_meas hM hk_bdd hdisj hS₁ hS₂ hε

/-- Theoretical rejection threshold for the biased MMD two-sample test at nominal level `\alpha_1`:
`\mathrm{threshold}_{\alpha_1} := \sqrt{M^2 / \min(|S_1|, |S_2|)}
\cdot (4 + 2\sqrt{\log(2 / \alpha_1)})`. -/
noncomputable def mmdThreshold (M α₁ : ℝ) (S₁ S₂ : Finset ℤ) : ℝ :=
  √(M ^ 2 / (min S₁.card S₂.card : ℝ)) * (4 + 2 * √(Real.log (2 / α₁)))

/-- Definitional equation for `mmdThreshold`. -/
theorem mmdThreshold_def (M α₁ : ℝ) (S₁ S₂ : Finset ℤ) :
    mmdThreshold M α₁ S₁ S₂ =
      √(M ^ 2 / (min S₁.card S₂.card : ℝ)) * (4 + 2 * √(Real.log (2 / α₁))) := rfl

/-- Theoretical-threshold biased MMD two-sample test: returns `1` when both segments are nonempty
and `\mathrm{MMD}_b(S_1, S_2) > \mathrm{threshold}_{\alpha_1}`, and `0` otherwise. -/
noncomputable def mmdThresholdTest (hk : Matrix.PosSemidef k) (M α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : ℕ :=
  if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdThreshold M α₁ S₁ S₂ < empMMD hk S₁ S₂ z then 1 else 0

/-- Definitional equation for `mmdThresholdTest`. -/
theorem mmdThresholdTest_def (hk : Matrix.PosSemidef k) (M α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    mmdThresholdTest hk M α₁ S₁ S₂ z =
      if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdThreshold M α₁ S₁ S₂ < empMMD hk S₁ S₂ z then 1 else 0 :=
  rfl

/-- The theoretical threshold upper-bounds the exact Gretton concentration threshold. -/
theorem exact_gretton_threshold_le_mmdThreshold {M α₁ : ℝ} (hα₀ : 0 < α₁) (hα₁ : α₁ ≤ 1)
    {S₁ S₂ : Finset ℤ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) +
        √(2 * M ^ 2 * (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * Real.log (2 / α₁)) ≤
      mmdThreshold M α₁ S₁ S₂ := by
  let s : ℝ := (min S₁.card S₂.card : ℝ)
  have hs_pos : 0 < s := lt_min (Nat.cast_pos.2 hS₁.card_pos) (Nat.cast_pos.2 hS₂.card_pos)
  have hs_le₁ : s ≤ (S₁.card : ℝ) := min_le_left _ _
  have hs_le₂ : s ≤ (S₂.card : ℝ) := min_le_right _ _
  have hlog_nonneg : 0 ≤ Real.log (2 / α₁) := Real.log_nonneg ((one_le_div hα₀).2 (by linarith))
  have hterm₁ : √(M ^ 2 / (S₁.card : ℝ)) ≤ √(M ^ 2 / s) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg M) hs_pos hs_le₁)
  have hterm₂ : √(M ^ 2 / (S₂.card : ℝ)) ≤ √(M ^ 2 / s) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg M) hs_pos hs_le₂)
  have hinv : 1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ) ≤ 2 / s := by
    calc
      1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ) ≤ 1 / s + 1 / s :=
        add_le_add (one_div_le_one_div_of_le hs_pos hs_le₁) (one_div_le_one_div_of_le hs_pos hs_le₂)
      _ = 2 / s := by ring
  have hrad :
      2 * M ^ 2 * (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * Real.log (2 / α₁) ≤
        4 * (M ^ 2 / s) * Real.log (2 / α₁) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity))
      hlog_nonneg).trans_eq (by ring)
  have hsqrt_eps :
      √(2 * M ^ 2 * (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * Real.log (2 / α₁)) ≤
        2 * √(M ^ 2 / s) * √(Real.log (2 / α₁)) := by
    refine (Real.sqrt_le_sqrt hrad).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * (M ^ 2 / s)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [mmdThreshold_def]
  change _ ≤ √(M ^ 2 / s) * (4 + 2 * √(Real.log (2 / α₁)))
  linarith

/-- **Finite-sample level control of the theoretical-threshold MMD two-sample test.** For a
measurable positive semidefinite kernel satisfying `0 \le k \le M^2` with `0 < M` and significance
level `\alpha_1 \in (0, 1]`, `mmdThresholdTest hk M α₁` satisfies `IsLevelTwoSampleTest`. -/
theorem isLevelTwoSampleTest_mmdThresholdTest (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) {M α₁ : ℝ} (hM : 0 < M)
    (hα₀ : 0 < α₁) (hα₁ : α₁ ≤ 1) (hk_bdd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ M ^ 2) :
    IsLevelTwoSampleTest Ω ZSpace (mmdThresholdTest hk M α₁) α₁ where
  val_zero_or_one S₁ S₂ z := by rw [mmdThresholdTest_def]; split_ifs <;> simp
  eq_zero_of_empty_left S₂ z := by simp [mmdThresholdTest_def]
  eq_zero_of_empty_right S₁ z := by simp [mmdThresholdTest_def]
  congr_on S₁ S₂ z₁ z₂ hz := by
    rw [mmdThresholdTest_def, mmdThresholdTest_def, empMMD_congr_on hk hz]
  measurable_reject S₁ S₂ := by
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · have hset : {z : ℤ → ZSpace | mmdThresholdTest hk M α₁ S₁ S₂ z = 1} =
          {z : ℤ → ZSpace | mmdThreshold M α₁ S₁ S₂ < empMMD hk S₁ S₂ z} := by
        ext z; simp only [Set.mem_ofPred_eq, mmdThresholdTest_def, hne, true_and]
        split_ifs with h <;> simp [h]
      rw [hset]; exact measurableSet_lt measurable_const (measurable_empMMD hk hk_meas S₁ S₂)
    · rw [show {z : ℤ → ZSpace | mmdThresholdTest hk M α₁ S₁ S₂ z = 1} = ∅
        from set_ite_nonempty_eq_empty hne _]
      exact MeasurableSet.empty
  level_bound ν _ Z P₀ _ S₁ S₂ hdisj hZ_meas hZ_indep hZ_law := by
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · rcases hne with ⟨hS₁, hS₂⟩
      set ε : ℝ := √(2 * M ^ 2 * (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * Real.log (2 / α₁))
      have hlog_nonneg : 0 ≤ Real.log (2 / α₁) := Real.log_nonneg ((one_le_div hα₀).2 (by linarith))
      have hthresh := exact_gretton_threshold_le_mmdThreshold (M := M) hα₀ hα₁ hS₁ hS₂
      have hsub :
          {ω | mmdThresholdTest hk M α₁ S₁ S₂ (fun i ↦ Z i ω) = 1} ⊆
            {ω | 2 * (√(M ^ 2 / (S₁.card : ℝ)) + √(M ^ 2 / (S₂.card : ℝ))) + ε <
              empMMD hk S₁ S₂ (fun i ↦ Z i ω)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, mmdThresholdTest_def, hS₁, hS₂, true_and] at hω ⊢
        split_ifs at hω with hlt
        exact lt_of_le_of_lt hthresh hlt
      have htail := mmd_gretton_tail_le hk hk_meas hM.le hk_bdd Z P₀ hdisj hS₁ hS₂ hZ_meas
        hZ_indep hZ_law (ε := ε) (Real.sqrt_nonneg _)
      refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
      have hε_sq : ε ^ 2 =
          2 * M ^ 2 * (1 / (S₁.card : ℝ) + 1 / (S₂.card : ℝ)) * Real.log (2 / α₁) :=
        Real.sq_sqrt (by positivity)
      have hn₁ : (S₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₁.card_pos.ne'
      have hn₂ : (S₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS₂.card_pos.ne'
      have hsum : (S₁.card : ℝ) + (S₂.card : ℝ) ≠ 0 := by positivity
      have hexp :
          -ε ^ 2 * (S₁.card : ℝ) * (S₂.card : ℝ) /
            (2 * M ^ 2 * ((S₁.card : ℝ) + (S₂.card : ℝ))) = -Real.log (2 / α₁) := by
        rw [hε_sq]; field_simp [hM.ne', hn₁, hn₂, hsum]; ring
      rw [hexp, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα₀)]
      field_simp [hα₀.ne']
    · rw [show {ω | mmdThresholdTest hk M α₁ S₁ S₂ (fun i ↦ Z i ω) = 1} = ∅
        from set_ite_nonempty_eq_empty hne _, measureReal_empty]
      exact hα₀.le

end ThresholdTest

/-! ### 4. Finite-Indexed Empirical MMD and Permutation MMD Two-Sample Tests -/

section PermutationMMD

variable {ZSpace : Type*} {k : ZSpace → ZSpace → ℝ}

/-- Biased empirical MMD comparing the first `m₁` and last `m₂` entries of a finite pooled sample
`x : Fin (m₁ + m₂) → ZSpace`. -/
noncomputable def empMMDFin (hk : Matrix.PosSemidef k) (m₁ m₂ : ℕ)
    (x : Fin (m₁ + m₂) → ZSpace) : ℝ :=
  ‖((m₁ : ℝ)⁻¹) • ∑ i : Fin m₁, hk.kolmogorovFeature (x (Fin.castAdd m₂ i)) -
    ((m₂ : ℝ)⁻¹) • ∑ j : Fin m₂, hk.kolmogorovFeature (x (Fin.natAdd m₁ j))‖

/-- Definitional equation for `empMMDFin`. -/
theorem empMMDFin_def (hk : Matrix.PosSemidef k) (m₁ m₂ : ℕ) (x : Fin (m₁ + m₂) → ZSpace) :
    empMMDFin hk m₁ m₂ x =
      ‖((m₁ : ℝ)⁻¹) • ∑ i : Fin m₁, hk.kolmogorovFeature (x (Fin.castAdd m₂ i)) -
        ((m₂ : ℝ)⁻¹) • ∑ j : Fin m₂, hk.kolmogorovFeature (x (Fin.natAdd m₁ j))‖ := rfl

/-- `empMMDFin` is nonnegative. -/
theorem empMMDFin_nonneg (hk : Matrix.PosSemidef k) (m₁ m₂ : ℕ) (x : Fin (m₁ + m₂) → ZSpace) :
    0 ≤ empMMDFin hk m₁ m₂ x := norm_nonneg _

/-- Double-sum kernel expansion of `empMMDFin hk m₁ m₂ x ^ 2`. -/
theorem empMMDFin_sq_eq_double_sum (hk : Matrix.PosSemidef k) (m₁ m₂ : ℕ)
    (x : Fin (m₁ + m₂) → ZSpace) :
    empMMDFin hk m₁ m₂ x ^ 2 =
      ((m₁ : ℝ) ^ 2)⁻¹ * (∑ i : Fin m₁, ∑ j : Fin m₁,
          k (x (Fin.castAdd m₂ i)) (x (Fin.castAdd m₂ j))) +
      ((m₂ : ℝ) ^ 2)⁻¹ * (∑ i : Fin m₂, ∑ j : Fin m₂,
          k (x (Fin.natAdd m₁ i)) (x (Fin.natAdd m₁ j))) -
      2 * ((m₁ : ℝ) * (m₂ : ℝ))⁻¹ * (∑ i : Fin m₁, ∑ j : Fin m₂,
          k (x (Fin.castAdd m₂ i)) (x (Fin.natAdd m₁ j))) :=
  norm_sub_avg_kolmogorovFeature_sq hk Finset.univ Finset.univ (m₁ : ℝ) (m₂ : ℝ)
    (fun i : Fin m₁ ↦ x (Fin.castAdd m₂ i)) (fun j : Fin m₂ ↦ x (Fin.natAdd m₁ j))

/-- Measurability of `empMMDFin hk m₁ m₂` assuming only joint measurability of `k`. -/
theorem measurable_empMMDFin [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (m₁ m₂ : ℕ) :
    Measurable (empMMDFin hk m₁ m₂) := by
  have hsq : Measurable (fun x : Fin (m₁ + m₂) → ZSpace ↦ empMMDFin hk m₁ m₂ x ^ 2) := by
    rw [show (fun x ↦ empMMDFin hk m₁ m₂ x ^ 2) = fun x ↦
        ((m₁ : ℝ) ^ 2)⁻¹ * (∑ i : Fin m₁, ∑ j : Fin m₁,
            k (x (Fin.castAdd m₂ i)) (x (Fin.castAdd m₂ j))) +
        ((m₂ : ℝ) ^ 2)⁻¹ * (∑ i : Fin m₂, ∑ j : Fin m₂,
            k (x (Fin.natAdd m₁ i)) (x (Fin.natAdd m₁ j))) -
        2 * ((m₁ : ℝ) * (m₂ : ℝ))⁻¹ * (∑ i : Fin m₁, ∑ j : Fin m₂,
            k (x (Fin.castAdd m₂ i)) (x (Fin.natAdd m₁ j)))
      from funext (empMMDFin_sq_eq_double_sum hk m₁ m₂)]
    exact (((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ
          (Fin.castAdd m₂) (Fin.castAdd m₂)).const_mul _).add
        ((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ
          (Fin.natAdd m₁) (Fin.natAdd m₁)).const_mul _)).sub
      ((measurable_double_sum_kernel hk_meas Finset.univ Finset.univ
        (Fin.castAdd m₂) (Fin.natAdd m₁)).const_mul _)
  rw [show empMMDFin hk m₁ m₂ = fun x ↦ √(empMMDFin hk m₁ m₂ x ^ 2)
    from funext fun x ↦ (Real.sqrt_sq (empMMDFin_nonneg hk m₁ m₂ x)).symm]
  exact hsq.sqrt

/-- Canonical enumeration of indices in `S₁` followed by indices in `S₂`. -/
def pooledIndex (S₁ S₂ : Finset ℤ) : Fin (S₁.card + S₂.card) → ℤ :=
  Fin.append (fun i : Fin S₁.card ↦ (S₁.orderEmbOfFin rfl i : ℤ))
    (fun j : Fin S₂.card ↦ (S₂.orderEmbOfFin rfl j : ℤ))

/-- Left-block evaluation of `pooledIndex`. -/
@[simp, grind =]
theorem pooledIndex_castAdd (S₁ S₂ : Finset ℤ) (i : Fin S₁.card) :
    pooledIndex S₁ S₂ (Fin.castAdd S₂.card i) = S₁.orderEmbOfFin rfl i :=
  Fin.append_left _ _ i

/-- Right-block evaluation of `pooledIndex`. -/
@[simp, grind =]
theorem pooledIndex_natAdd (S₁ S₂ : Finset ℤ) (j : Fin S₂.card) :
    pooledIndex S₁ S₂ (Fin.natAdd S₁.card j) = S₂.orderEmbOfFin rfl j :=
  Fin.append_right _ _ j

/-- Every entry of `pooledIndex S₁ S₂` lies in `S₁ ∪ S₂`. -/
theorem pooledIndex_mem_union (S₁ S₂ : Finset ℤ) (t : Fin (S₁.card + S₂.card)) :
    pooledIndex S₁ S₂ t ∈ S₁ ∪ S₂ := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
  · rw [pooledIndex_castAdd]; exact Finset.mem_union_left S₂ (S₁.orderEmbOfFin_mem rfl i)
  · rw [pooledIndex_natAdd]; exact Finset.mem_union_right S₁ (S₂.orderEmbOfFin_mem rfl j)

private lemma pooledIndex_injective {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) :
    Function.Injective (pooledIndex S₁ S₂) := by
  intro t₁ t₂
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) t₁ <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) t₂ <;> intro heq
  · rw [pooledIndex_castAdd, pooledIndex_castAdd] at heq
    exact congrArg (Fin.castAdd S₂.card) ((S₁.orderEmbOfFin rfl).injective heq)
  · rw [pooledIndex_castAdd, pooledIndex_natAdd] at heq
    exact absurd (heq ▸ S₁.orderEmbOfFin_mem rfl i₁)
      (Finset.disjoint_right.1 hdisj (S₂.orderEmbOfFin_mem rfl j₂))
  · rw [pooledIndex_natAdd, pooledIndex_castAdd] at heq
    exact absurd (heq ▸ S₂.orderEmbOfFin_mem rfl j₁)
      (Finset.disjoint_left.1 hdisj (S₁.orderEmbOfFin_mem rfl i₂))
  · rw [pooledIndex_natAdd, pooledIndex_natAdd] at heq
    exact congrArg (Fin.natAdd S₁.card) ((S₂.orderEmbOfFin rfl).injective heq)

/-- Canonical bijection `Fin (S₁.card + S₂.card) ≃ ↥(S₁ ∪ S₂)` for disjoint segments `S₁, S₂`. -/
noncomputable def pooledEquiv {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂) :
    Fin (S₁.card + S₂.card) ≃ ↥(S₁ ∪ S₂) :=
  Equiv.ofBijective (fun t ↦ ⟨pooledIndex S₁ S₂ t, pooledIndex_mem_union S₁ S₂ t⟩) <| by
    have hinj : Function.Injective
        (fun t : Fin (S₁.card + S₂.card) ↦
          (⟨pooledIndex S₁ S₂ t, pooledIndex_mem_union S₁ S₂ t⟩ : ↥(S₁ ∪ S₂))) :=
      fun _ _ h ↦ pooledIndex_injective hdisj (congrArg Subtype.val h)
    have hcard : Fintype.card (Fin (S₁.card + S₂.card)) = Fintype.card ↥(S₁ ∪ S₂) := by
      rw [Fintype.card_fin, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩

/-- The underlying integer index of `pooledEquiv hdisj t` is `pooledIndex S₁ S₂ t`. -/
@[simp, grind =]
theorem pooledEquiv_val {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (t : Fin (S₁.card + S₂.card)) :
    (pooledEquiv hdisj t).1 = pooledIndex S₁ S₂ t := rfl

/-- Canonical pooled observation tuple concatenating `(z_i)_{i \in S_1}` and `(z_j)_{j \in S_2}`. -/
def pooledSample (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : Fin (S₁.card + S₂.card) → ZSpace :=
  fun t ↦ z (pooledIndex S₁ S₂ t)

/-- Pointwise evaluation of `pooledSample`. -/
@[simp, grind =]
theorem pooledSample_apply (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) (t : Fin (S₁.card + S₂.card)) :
    pooledSample S₁ S₂ z t = z (pooledIndex S₁ S₂ t) := rfl

/-- Locality of `pooledSample` on `S₁ ∪ S₂`. -/
theorem pooledSample_congr_on {S₁ S₂ : Finset ℤ} {z₁ z₂ : ℤ → ZSpace}
    (hz : ∀ i ∈ S₁ ∪ S₂, z₁ i = z₂ i) :
    pooledSample S₁ S₂ z₁ = pooledSample S₁ S₂ z₂ :=
  funext fun t ↦ hz (pooledIndex S₁ S₂ t) (pooledIndex_mem_union S₁ S₂ t)

/-- Measurability of `pooledSample S₁ S₂`. -/
theorem measurable_pooledSample [MeasurableSpace ZSpace] (S₁ S₂ : Finset ℤ) :
    Measurable (pooledSample (ZSpace := ZSpace) S₁ S₂) :=
  measurable_pi_iff.2 fun t ↦ measurable_pi_apply (pooledIndex S₁ S₂ t)

/-- `empMMDFin` on `pooledSample S₁ S₂ z` coincides identically with `empMMD hk S₁ S₂ z`. -/
@[simp, grind =]
theorem empMMDFin_pooledSample (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    empMMDFin hk S₁.card S₂.card (pooledSample S₁ S₂ z) = empMMD hk S₁ S₂ z := by
  have h1 : ∑ i : Fin S₁.card, hk.kolmogorovFeature (pooledSample S₁ S₂ z (Fin.castAdd S₂.card i)) =
      ∑ i ∈ S₁, hk.kolmogorovFeature (z i) := by
    simp_rw [pooledSample_apply, pooledIndex_castAdd]
    exact (Fintype.sum_equiv (S₁.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S₁ fun a ↦ hk.kolmogorovFeature (z a))
  have h2 : ∑ j : Fin S₂.card, hk.kolmogorovFeature (pooledSample S₁ S₂ z (Fin.natAdd S₁.card j)) =
      ∑ j ∈ S₂, hk.kolmogorovFeature (z j) := by
    simp_rw [pooledSample_apply, pooledIndex_natAdd]
    exact (Fintype.sum_equiv (S₂.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S₂ fun a ↦ hk.kolmogorovFeature (z a))
  rw [empMMDFin_def, empMMD_def, empMeanEmbedding_def, empMeanEmbedding_def, h1, h2]

/-- Reindexing `pooledSample S₁ S₂ z` by a permutation `σ` matches `empMMD` on the observations
permuted by the conjugated permutation of `S₁ ∪ S₂`. -/
theorem empMMDFin_smul_pooledSample_eq (hk : Matrix.PosSemidef k) {S₁ S₂ : Finset ℤ}
    (hdisj : Disjoint S₁ S₂) (σ : Equiv.Perm (Fin (S₁.card + S₂.card))) (z : ℤ → ZSpace) :
    empMMDFin hk S₁.card S₂.card (DomMulAct.mk σ • pooledSample S₁ S₂ z) =
      empMMD hk S₁ S₂ (fun i ↦
        if hi : i ∈ S₁ ∪ S₂ then
          z (pooledEquiv hdisj (σ ((pooledEquiv hdisj).symm ⟨i, hi⟩))).1
        else z i) := by
  rw [← empMMDFin_pooledSample hk S₁ S₂]
  congr 1; funext t
  change pooledSample S₁ S₂ z (σ t) = _
  rw [pooledSample_apply, pooledSample_apply]
  split_ifs with hi
  · have hsymm : (pooledEquiv hdisj).symm ⟨pooledIndex S₁ S₂ t, hi⟩ = t :=
      (pooledEquiv hdisj).symm_apply_apply t
    rw [hsymm, pooledEquiv_val]
  · exact absurd (pooledIndex_mem_union S₁ S₂ t) hi

private lemma map_pooledSample_eq_pi {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ZSpace]
    {ν : Measure Ω}
    {Z : ℤ → Ω → ZSpace} {P₀ : Measure ZSpace}
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (hZ_meas : ∀ i ∈ S₁ ∪ S₂, Measurable (Z i))
    (hZ_indep : iIndepFun (fun i : ↥(S₁ ∪ S₂) ↦ Z i.1) ν)
    (hZ_law : ∀ i ∈ S₁ ∪ S₂, Measure.map (Z i) ν = P₀) :
    ν.map (fun ω ↦ pooledSample S₁ S₂ (fun i ↦ Z i ω)) =
      Measure.pi (fun _ : Fin (S₁.card + S₂.card) ↦ P₀) := by
  have hindep_fin : iIndepFun (fun t : Fin (S₁.card + S₂.card) ↦ Z (pooledIndex S₁ S₂ t)) ν :=
    hZ_indep.precomp (pooledEquiv hdisj).injective
  have hmeas_fin : ∀ t : Fin (S₁.card + S₂.card), AEMeasurable (Z (pooledIndex S₁ S₂ t)) ν :=
    fun t ↦ (hZ_meas _ (pooledIndex_mem_union S₁ S₂ t)).aemeasurable
  refine (hindep_fin.map_fun_eq_pi_map hmeas_fin).trans ?_
  congr 1; funext t; exact hZ_law _ (pooledIndex_mem_union S₁ S₂ t)

/-- Exact permutation `p`-value for biased empirical MMD over all permutations of the pooled
sample. -/
noncomputable def mmdExactPermPValue (hk : Matrix.PosSemidef k)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : ℝ :=
  randomizationPValue (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))
    (empMMDFin hk S₁.card S₂.card) (pooledSample S₁ S₂ z)

/-- Definitional equation for `mmdExactPermPValue`. -/
theorem mmdExactPermPValue_def (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    mmdExactPermPValue hk S₁ S₂ z =
      randomizationPValue (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))
        (empMMDFin hk S₁.card S₂.card) (pooledSample S₁ S₂ z) := rfl

/-- Exact permutation MMD `p`-value lies in `[0, 1]`. -/
theorem mmdExactPermPValue_nonneg (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    0 ≤ mmdExactPermPValue hk S₁ S₂ z := randomizationPValue_nonneg _ _ _

/-- Upper bound `mmdExactPermPValue ≤ 1`. -/
theorem mmdExactPermPValue_le_one (hk : Matrix.PosSemidef k) (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    mmdExactPermPValue hk S₁ S₂ z ≤ 1 := randomizationPValue_le_one _ _ _

/-- Measurability of `mmdExactPermPValue hk S₁ S₂` on `ℤ → ZSpace`. -/
theorem measurable_mmdExactPermPValue [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) (S₁ S₂ : Finset ℤ) :
    Measurable (mmdExactPermPValue hk S₁ S₂) :=
  (measurable_randomizationPValue _ (measurable_empMMDFin hk hk_meas S₁.card S₂.card)).comp
    (measurable_pooledSample S₁ S₂)

/-- Exact permutation MMD two-sample test at nominal level `\alpha_1`: returns `1` when both
segments are nonempty and the exact permutation `p`-value is strictly below `\alpha_1`, and `0`
otherwise. -/
noncomputable def mmdExactPermTest (hk : Matrix.PosSemidef k) (α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) : ℕ :=
  if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdExactPermPValue hk S₁ S₂ z < α₁ then 1 else 0

/-- Definitional equation for `mmdExactPermTest`. -/
theorem mmdExactPermTest_def (hk : Matrix.PosSemidef k) (α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace) :
    mmdExactPermTest hk α₁ S₁ S₂ z =
      if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdExactPermPValue hk S₁ S₂ z < α₁ then 1 else 0 := rfl

/-- **Exact non-asymptotic level control of the exact permutation MMD two-sample test.** For any
jointly measurable positive semidefinite kernel `k` and any `\alpha_1 \ge 0`, `mmdExactPermTest`
satisfies `IsLevelTwoSampleTest`. -/
theorem isLevelTwoSampleTest_mmdExactPermTest (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace ZSpace] (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k)) {α₁ : ℝ} (hα : 0 ≤ α₁) :
    IsLevelTwoSampleTest Ω ZSpace (mmdExactPermTest hk α₁) α₁ where
  val_zero_or_one S₁ S₂ z := by rw [mmdExactPermTest_def]; split_ifs <;> simp
  eq_zero_of_empty_left S₂ z := by simp [mmdExactPermTest_def]
  eq_zero_of_empty_right S₁ z := by simp [mmdExactPermTest_def]
  congr_on S₁ S₂ z₁ z₂ hz := by
    rw [mmdExactPermTest_def, mmdExactPermTest_def, mmdExactPermPValue_def, mmdExactPermPValue_def,
      pooledSample_congr_on hz]
  measurable_reject S₁ S₂ := by
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · have hset : {z : ℤ → ZSpace | mmdExactPermTest hk α₁ S₁ S₂ z = 1} =
          {z : ℤ → ZSpace | mmdExactPermPValue hk S₁ S₂ z < α₁} := by
        ext z; simp only [Set.mem_ofPred_eq, mmdExactPermTest_def, hne, true_and]
        split_ifs with h <;> simp [h]
      rw [hset]
      exact measurableSet_lt (measurable_mmdExactPermPValue hk hk_meas S₁ S₂) measurable_const
    · rw [show {z : ℤ → ZSpace | mmdExactPermTest hk α₁ S₁ S₂ z = 1} = ∅
        from set_ite_nonempty_eq_empty hne _]
      exact MeasurableSet.empty
  level_bound ν _ Z P₀ _ S₁ S₂ hdisj hZ_meas hZ_indep hZ_law := by
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · let f : Ω → Fin (S₁.card + S₂.card) → ZSpace :=
        fun ω ↦ pooledSample S₁ S₂ (fun i ↦ Z i ω)
      have hf_meas : Measurable f :=
        measurable_pi_iff.2 fun t ↦ hZ_meas _ (pooledIndex_mem_union S₁ S₂ t)
      have hf_map : ν.map f = Measure.pi (fun _ : Fin (S₁.card + S₂.card) ↦ P₀) :=
        map_pooledSample_eq_pi hdisj hZ_meas hZ_indep hZ_law
      let E : Set (Fin (S₁.card + S₂.card) → ZSpace) :=
        {x | randomizationPValue (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))
          (empMMDFin hk S₁.card S₂.card) x ≤ α₁}
      have hE : MeasurableSet E :=
        measurableSet_le
          (measurable_randomizationPValue _ (measurable_empMMDFin hk hk_meas S₁.card S₂.card))
          measurable_const
      have hsub : {ω | mmdExactPermTest hk α₁ S₁ S₂ (fun i ↦ Z i ω) = 1} ⊆ f ⁻¹' E := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, f, mmdExactPermTest_def, hne,
          true_and] at hω ⊢
        split_ifs at hω with hlt
        exact hlt.le
      refine (measureReal_mono hsub).trans ?_
      rw [Measure.real, ← Measure.map_apply hf_meas hE, hf_map, ← Measure.real]
      exact measureReal_permutation_pi_le P₀ (measurable_empMMDFin hk hk_meas S₁.card S₂.card) hα
    · rw [show {ω | mmdExactPermTest hk α₁ S₁ S₂ (fun i ↦ Z i ω) = 1} = ∅
        from set_ite_nonempty_eq_empty hne _, measureReal_empty]
      exact hα

/-- `+1`-adjusted Monte Carlo permutation `p`-value for biased empirical MMD using `B` permutations:
`\widehat{p} = (B + 1)^{-1}(1 + \sum_{b=1}^B \mathbf{1}_{\mathrm{MMD}_b^{(b)} \ge
\mathrm{MMD}_b^{\mathrm{obs}}})`. -/
noncomputable def mmdMonteCarloPValue (hk : Matrix.PosSemidef k) {B : ℕ}
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) : ℝ :=
  monteCarloPValue (empMMDFin hk S₁.card S₂.card) (pooledSample S₁ S₂ z) g

/-- Definitional equation for `mmdMonteCarloPValue`. -/
theorem mmdMonteCarloPValue_def (hk : Matrix.PosSemidef k) {B : ℕ}
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    mmdMonteCarloPValue hk S₁ S₂ z g =
      monteCarloPValue (empMMDFin hk S₁.card S₂.card) (pooledSample S₁ S₂ z) g := rfl

/-- Lower bound `(B + 1)^{-1} \le \widehat{p}` for `mmdMonteCarloPValue`. -/
theorem inv_succ_le_mmdMonteCarloPValue (hk : Matrix.PosSemidef k) {B : ℕ}
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    (((B + 1 : ℕ) : ℝ))⁻¹ ≤ mmdMonteCarloPValue hk S₁ S₂ z g :=
  inv_succ_le_monteCarloPValue _ _ _

/-- Upper bound `\widehat{p} \le 1` for `mmdMonteCarloPValue`. -/
theorem mmdMonteCarloPValue_le_one (hk : Matrix.PosSemidef k) {B : ℕ}
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    mmdMonteCarloPValue hk S₁ S₂ z g ≤ 1 :=
  monteCarloPValue_le_one _ _ _

/-- Monte Carlo permutation MMD two-sample test at nominal level `\alpha_1`: returns `1` when both
segments are nonempty and `\widehat{p} < \alpha_1`, and `0` otherwise. -/
noncomputable def mmdMonteCarloPermTest (hk : Matrix.PosSemidef k) {B : ℕ} (α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) : ℕ :=
  if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdMonteCarloPValue hk S₁ S₂ z g < α₁ then 1 else 0

/-- Definitional equation for `mmdMonteCarloPermTest`. -/
theorem mmdMonteCarloPermTest_def (hk : Matrix.PosSemidef k) {B : ℕ} (α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    mmdMonteCarloPermTest hk α₁ S₁ S₂ z g =
      if S₁.Nonempty ∧ S₂.Nonempty ∧ mmdMonteCarloPValue hk S₁ S₂ z g < α₁ then 1 else 0 := rfl

/-- `mmdMonteCarloPermTest` takes values in `{0, 1}`. -/
theorem mmdMonteCarloPermTest_val_zero_or_one (hk : Matrix.PosSemidef k) {B : ℕ} (α₁ : ℝ)
    (S₁ S₂ : Finset ℤ) (z : ℤ → ZSpace)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    mmdMonteCarloPermTest hk α₁ S₁ S₂ z g = 0 ∨ mmdMonteCarloPermTest hk α₁ S₁ S₂ z g = 1 := by
  rw [mmdMonteCarloPermTest_def]; split_ifs <;> simp

/-- Locality of `mmdMonteCarloPermTest` in `z` on `S₁ ∪ S₂`. -/
theorem mmdMonteCarloPermTest_congr_on (hk : Matrix.PosSemidef k) {B : ℕ} (α₁ : ℝ)
    {S₁ S₂ : Finset ℤ} {z₁ z₂ : ℤ → ZSpace} (hz : ∀ i ∈ S₁ ∪ S₂, z₁ i = z₂ i)
    (g : Fin B → DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))) :
    mmdMonteCarloPermTest hk α₁ S₁ S₂ z₁ g = mmdMonteCarloPermTest hk α₁ S₁ S₂ z₂ g := by
  rw [mmdMonteCarloPermTest_def, mmdMonteCarloPermTest_def, mmdMonteCarloPValue_def,
    mmdMonteCarloPValue_def, pooledSample_congr_on hz]

/-- **Exact finite-sample level control of the Monte Carlo permutation MMD two-sample test.**
For any `B : ℕ`, `\alpha_1 \ge 0`, and jointly measurable positive semidefinite kernel `k`, when
`(Z_i)_{i \in S_1 \cup S_2}` are i.i.d. with law `P₀` under `ν` and `B` permutations are drawn
independently and uniformly from `DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))`, the rejection
probability of `mmdMonteCarloPermTest` under the product law is at most `\alpha_1`. -/
theorem mmdMonteCarloPermTest_level_le {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ZSpace]
    (hk : Matrix.PosSemidef k) (hk_meas : Measurable (Function.uncurry k))
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ℤ → Ω → ZSpace) (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (S₁ S₂ : Finset ℤ)
    [MeasurableSpace (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))]
    [MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))]
    (hdisj : Disjoint S₁ S₂)
    (hZ_meas : ∀ i ∈ S₁ ∪ S₂, Measurable (Z i))
    (hZ_indep : iIndepFun (fun i : ↥(S₁ ∪ S₂) ↦ Z i.1) ν)
    (hZ_law : ∀ i ∈ S₁ ∪ S₂, Measure.map (Z i) ν = P₀)
    (B : ℕ) {α₁ : ℝ} (hα : 0 ≤ α₁) :
    (ν.prod (Measure.pi fun _ : Fin B ↦
        uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card))))))).real
      {p | mmdMonteCarloPermTest hk α₁ S₁ S₂ (fun i ↦ Z i p.1) p.2 = 1} ≤ α₁ := by
  let G := DomMulAct (Equiv.Perm (Fin (S₁.card + S₂.card)))
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set Q : Measure (Fin B → G) := Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G)
  by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
  · let f : Ω → Fin (S₁.card + S₂.card) → ZSpace :=
      fun ω ↦ pooledSample S₁ S₂ (fun i ↦ Z i ω)
    have hf_meas : Measurable f :=
      measurable_pi_iff.2 fun t ↦ hZ_meas _ (pooledIndex_mem_union S₁ S₂ t)
    have hf_map : ν.map f = Measure.pi (fun _ : Fin (S₁.card + S₂.card) ↦ P₀) :=
      map_pooledSample_eq_pi hdisj hZ_meas hZ_indep hZ_law
    have hprod_map :
        (ν.prod Q).map (Prod.map f id) =
          (Measure.pi (fun _ : Fin (S₁.card + S₂.card) ↦ P₀)).prod Q := by
      rw [← Measure.map_prod_map ν Q hf_meas measurable_id, hf_map, Measure.map_id]
    let E : Set ((Fin (S₁.card + S₂.card) → ZSpace) × (Fin B → G)) :=
      {q | monteCarloPValue (empMMDFin hk S₁.card S₂.card) q.1 q.2 ≤ α₁}
    have hE : MeasurableSet E :=
      measurableSet_le
        (measurable_monteCarloPValue_uncurry (measurable_empMMDFin hk hk_meas S₁.card S₂.card))
        measurable_const
    have hsub :
        {p : Ω × (Fin B → G) | mmdMonteCarloPermTest hk α₁ S₁ S₂ (fun i ↦ Z i p.1) p.2 = 1} ⊆
          (Prod.map f id) ⁻¹' E := by
      intro p hp
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, f,
        mmdMonteCarloPermTest_def, mmdMonteCarloPValue_def, hne, true_and] at hp ⊢
      split_ifs at hp with hlt
      exact hlt.le
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ← Measure.map_apply (hf_meas.prodMap measurable_id) hE, hprod_map,
      ← Measure.real]
    exact measureReal_prod_monteCarloPValue_le (isGroupInvariantLaw_domMulAct_pi P₀)
      (measurable_empMMDFin hk hk_meas S₁.card S₂.card) hα
  · rw [show {p : Ω × (Fin B → G) |
        mmdMonteCarloPermTest hk α₁ S₁ S₂ (fun i ↦ Z i p.1) p.2 = 1} = ∅
      from set_ite_nonempty_eq_empty hne _, measureReal_empty]
    exact hα

end PermutationMMD

end Papers.arxiv_2607_14814
