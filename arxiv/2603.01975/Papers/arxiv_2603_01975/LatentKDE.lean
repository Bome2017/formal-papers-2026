module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.SpectralEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Latent-Space Classification via Class-Conditional Density Estimation

This module formalizes Section 6 of `arXiv:2603.01975v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 6.1 (`def:latent_clouds`)**: class-conditional observation index sets `classIndices`
  (with cardinality `classCount D y`), latent sample clouds `latentCloudSet` in
  `EuclideanSpace ℝ (Fin r)`, and the closed-unit-ball support constraint `‖z‖ ≤ 1` on every class
  cloud.
- **Section 6.2 (`def:kde_classconditional`, `prop:kde_properties`)**: Parzen--Rosenblatt kernel
  density estimator `kdeEstimator` on `EuclideanSpace ℝ (Fin r)` equipped with canonical Lebesgue
  measure `MeasureTheory.volume`, dataset class-conditional KDE `kdeClassDensity`, nonnegativity,
  Bochner integrability, unit normalization `∫ z, kdeClassDensity ... z = 1`, and a concrete
  measurable unit-cube indicator kernel `unitCubeKernel r` proved nonnegative, integrable, and
  unit-mass in arbitrary dimension `r : ℕ`.
- **Section 6.3 (`def:empirical_priors`, `def:map_classifier`)**: empirical class priors
  `empiricalPrior` with probability-simplex properties, posterior scores `posteriorScore`,
  maximum a posteriori predicate `IsMapLabel`, deterministic measurable selector `mapLabelLatent`,
  one-hot latent and survey classifiers `mapClassifyLatent` and `mapClassifySurvey` valued in
  `labelSpace k`, uniform-prior equivalence to maximum likelihood (`IsMaxLikelihoodLabel`), and
  log-score equivalence (`logPosteriorScore`, `IsLogMapLabel`) for positive priors and densities.
- **Section 6.4 (`sec:kde_classification`)**: pointwise and integrated Bayes posterior-mass and
  misclassification-risk optimality (`bayesAccuracy`, `misclassificationRisk`) of any measurable
  MAP decision rule over all measurable decision rules `EuclideanSpace ℝ (Fin r) → Fin k`, plus a
  joint non-vacuity witness `kde_witness_joint_nonvacuity` on `sampleWitnessDataset`.

## Source correspondence

- `\label{def:latent_clouds}` (`DMM_paper_v1.tex:1215-1230`): `classIndices`,
  `card_classIndices_eq_classCount`, `latentCloudSet`, `norm_le_one_of_mem_latentCloudSet`,
  `latentCloudSet_subset_closedBall`.
- `\label{def:kde_classconditional}` (`DMM_paper_v1.tex:1236-1248`): `kdeEstimator`,
  `kdeClassDensity`, `unitCubeSet`, `unitCubeKernel`.
- `\label{prop:kde_properties}` (`DMM_paper_v1.tex:1250-1271`): `kdeEstimator_nonneg`,
  `integrable_kdeEstimator`, `integral_kdeEstimator_eq_one`, `kdeClassDensity_nonneg`,
  `integrable_kdeClassDensity`, `integral_kdeClassDensity_eq_one`,
  `kdeClassDensity_nonneg_and_integral_eq_one`.
- `\label{def:empirical_priors}` (`DMM_paper_v1.tex:1281-1289`): `empiricalPrior`,
  `empiricalPrior_nonneg`, `empiricalPrior_le_one`, `sum_empiricalPrior`.
- `\label{def:map_classifier}` (`DMM_paper_v1.tex:1291-1320`): `posteriorScore`, `IsMapLabel`,
  `mapLabelLatent`, `mapClassifyLatent`, `mapLabelSurvey`, `mapClassifySurvey`,
  `isMapLabel_iff_isMaxLikelihoodLabel_of_const_prior`,
  `isMapLabel_uniformPrior_iff_isMaxLikelihoodLabel`, `logPosteriorScore`, `IsLogMapLabel`,
  `isMapLabel_iff_isLogMapLabel`.
- Bayes optimality (`DMM_paper_v1.tex:1325-1334`): `pointwiseMisclassMass`, `bayesAccuracy`,
  `misclassificationRisk`, `bayesAccuracy_le_of_isMapLabel`,
  `misclassificationRisk_le_of_isMapLabel`, `misclassificationRisk_mapLabelLatent_le`.

## Formalization Notes

None (routine nondegeneracy guards `0 < classCount D y` for KDE unit normalization, `0 < D.size`
for empirical prior normalization, `0 < k` for argmax selection, and `0 < π y`, `0 < f y z` for
real log-score equivalence are made explicit).
-/

public section

namespace Papers.arxiv_2603_01975

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Section 6.1: Class-Conditional Latent Clouds and Unit-Ball Support -/

/-- Set of sample indices `j : Fin D.size` belonging to class `y : Fin k`. -/
def classIndices {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) : Finset (Fin D.size) :=
  Finset.univ.filter (fun j ↦ D.labels j = y)
/-- Unfolding lemma for `classIndices`. -/
theorem classIndices_def {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    classIndices D y = Finset.univ.filter (fun j ↦ D.labels j = y) := by rfl
/-- Membership characterization for `classIndices`. -/
@[simp, grind =] theorem mem_classIndices_iff {d k : ℕ} (D : LabeledDataset d k) (y : Fin k)
    (j : Fin D.size) : j ∈ classIndices D y ↔ D.labels j = y := by
  rw [classIndices_def, Finset.mem_filter]; simp
/-- The cardinality of `classIndices D y` equals `classCount D y`. -/
@[simp, grind =] theorem card_classIndices_eq_classCount {d k : ℕ} (D : LabeledDataset d k)
    (y : Fin k) : (classIndices D y).card = classCount D y := by rfl

/-- `classIndices D y` is nonempty if and only if `0 < classCount D y`. -/
theorem classIndices_nonempty_iff {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    (classIndices D y).Nonempty ↔ 0 < classCount D y := by
  rw [← Finset.card_pos, card_classIndices_eq_classCount]

/-- Partition identity: the class counts `classCount D y` sum over `y : Fin k` to `D.size`. -/
theorem sum_classCount_eq_size {d k : ℕ} (D : LabeledDataset d k) :
    ∑ y : Fin k, classCount D y = D.size := by
  simp_rw [← card_classIndices_eq_classCount, classIndices_def, Finset.card_filter]
  rw [Finset.sum_comm]; simp

/-- Each class count is bounded above by the total dataset size `D.size`. -/
theorem classCount_le_size {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    classCount D y ≤ D.size := by
  rw [← card_classIndices_eq_classCount]
  exact (Finset.card_le_univ (classIndices D y)).trans (by simp)

/-- Embedded latent point `π_r(x^(j))` of observation `j` in `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def latentSamplePoint {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (latentEmbed m U (D.features j))
/-- Unfolding lemma for `latentSamplePoint`. -/
theorem latentSamplePoint_def {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) :
    latentSamplePoint m U D j = WithLp.toLp 2 (latentEmbed m U (D.features j)) := by rfl
/-- Coordinate evaluation of `latentSamplePoint`. -/
@[simp, grind =] theorem latentSamplePoint_apply {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (j : Fin D.size) (i : Fin r) :
    (latentSamplePoint m U D j).ofLp i = latentEmbed m U (D.features j) i := by rfl

/-- Class-conditional latent sample cloud `Π_y = {π_r(x^(j)) : y^(j) = y}` in
`EuclideanSpace ℝ (Fin r)`. -/
noncomputable def latentCloudSet {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (y : Fin k) : Set (EuclideanSpace ℝ (Fin r)) :=
  {z | ∃ j : Fin D.size, D.labels j = y ∧ WithLp.toLp 2 (latentEmbed m U (D.features j)) = z}
/-- Unfolding lemma for `latentCloudSet`. -/
theorem latentCloudSet_def {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k) (y : Fin k) :
    latentCloudSet m U D y =
      {z | ∃ j : Fin D.size,
        D.labels j = y ∧ WithLp.toLp 2 (latentEmbed m U (D.features j)) = z} := by rfl
/-- Membership characterization for `latentCloudSet`. -/
@[simp, grind =] theorem mem_latentCloudSet_iff {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    z ∈ latentCloudSet m U D y ↔
      ∃ j : Fin D.size, D.labels j = y ∧ WithLp.toLp 2 (latentEmbed m U (D.features j)) = z := by
  rfl

/-- `latentCloudSet` equals the image of `classIndices D y` under `latentSamplePoint m U D`. -/
theorem latentCloudSet_eq_image_classIndices {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k) (y : Fin k) :
    latentCloudSet m U D y = latentSamplePoint m U D '' (classIndices D y : Set (Fin D.size)) := by
  ext z; simp [latentSamplePoint_def]

/-- Support constraint on class-conditional latent clouds: when `D.ValidSurvey m` and
`U.IsOrthonormalCols`, every point `z ∈ latentCloudSet m U D y` satisfies `‖z‖ ≤ 1`. -/
theorem norm_le_one_of_mem_latentCloudSet {q k r : ℕ} {m : Fin q → ℕ}
    {U : Matrix (Fin (surveyDim m)) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) {y : Fin k}
    {z : EuclideanSpace ℝ (Fin r)} (hz : z ∈ latentCloudSet m U D y) : ‖z‖ ≤ 1 := by
  obtain ⟨j, _, rfl⟩ := (mem_latentCloudSet_iff m U D y z).mp hz
  exact norm_latentEmbed_le_one hU (hD j)

/-- Set-inclusion form of the latent cloud support constraint: `Π_y ⊆ B_1^r(0)`. -/
theorem latentCloudSet_subset_closedBall {q k r : ℕ} {m : Fin q → ℕ}
    {U : Matrix (Fin (surveyDim m)) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) (y : Fin k) :
    latentCloudSet m U D y ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := fun z hz ↦ by
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_latentCloudSet hU hD hz

/-! ### Section 6.2: Kernel Density Estimation in `EuclideanSpace ℝ (Fin r)` -/

/-- General Parzen--Rosenblatt kernel density estimator on `EuclideanSpace ℝ (Fin r)` associated
with a finite index set `s`, sample locations `pts`, kernel `K`, and bandwidth `h`. -/
noncomputable def kdeEstimator {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) (K : EuclideanSpace ℝ (Fin r) → ℝ)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ((s.card : ℝ) * h ^ r)⁻¹ * ∑ j ∈ s, K (h⁻¹ • (z - pts j))
/-- Unfolding lemma for `kdeEstimator`. -/
theorem kdeEstimator_def {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) (K : EuclideanSpace ℝ (Fin r) → ℝ) (h : ℝ) :
    kdeEstimator s pts K h =
      fun z ↦ ((s.card : ℝ) * h ^ r)⁻¹ * ∑ j ∈ s, K (h⁻¹ • (z - pts j)) := by rfl
/-- Pointwise evaluation of `kdeEstimator`. -/
@[simp, grind =] theorem kdeEstimator_apply {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) (K : EuclideanSpace ℝ (Fin r) → ℝ)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    kdeEstimator s pts K h z = ((s.card : ℝ) * h ^ r)⁻¹ * ∑ j ∈ s, K (h⁻¹ • (z - pts j)) := by rfl

/-- Dataset class-conditional kernel density estimator `f̂_h(z | y)` in `EuclideanSpace ℝ (Fin r)`
over the latent cloud of class `y`. -/
noncomputable def kdeClassDensity {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (K : EuclideanSpace ℝ (Fin r) → ℝ) (h : ℝ) (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  kdeEstimator (classIndices D y) (latentSamplePoint m U D) K h z
/-- Unfolding lemma for `kdeClassDensity`. -/
theorem kdeClassDensity_def {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (K : EuclideanSpace ℝ (Fin r) → ℝ) (h : ℝ) (y : Fin k) :
    kdeClassDensity m U D K h y =
      kdeEstimator (classIndices D y) (latentSamplePoint m U D) K h := by rfl
/-- Pointwise formula for `kdeClassDensity` in terms of `classCount D y` and `latentEmbed`. -/
@[simp, grind =] theorem kdeClassDensity_apply {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    (K : EuclideanSpace ℝ (Fin r) → ℝ) (h : ℝ) (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    kdeClassDensity m U D K h y z =
      ((classCount D y : ℝ) * h ^ r)⁻¹ *
        ∑ j ∈ classIndices D y,
          K (h⁻¹ • (z - WithLp.toLp 2 (latentEmbed m U (D.features j)))) := by
  rw [kdeClassDensity_def, kdeEstimator_apply, card_classIndices_eq_classCount]; rfl

/-- Measurability of a shifted-and-scaled kernel `z ↦ K (h⁻¹ • (z - w))`. -/
theorem measurable_scaled_sub_kernel {r : ℕ} {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Measurable K) (h : ℝ) (w : EuclideanSpace ℝ (Fin r)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin r) ↦ K (h⁻¹ • (z - w))) :=
  hK.comp ((measurable_id.sub measurable_const).const_smul h⁻¹)

/-- Measurability of `kdeEstimator` for measurable `K`. -/
theorem measurable_kdeEstimator {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Measurable K) (h : ℝ) : Measurable (kdeEstimator s pts K h) := by
  rw [kdeEstimator_def]
  exact (Finset.measurable_sum s fun j _ ↦ measurable_scaled_sub_kernel hK h (pts j)).const_mul _

/-- Measurability of `kdeClassDensity` for measurable `K`. -/
theorem measurable_kdeClassDensity {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    {K : EuclideanSpace ℝ (Fin r) → ℝ} (hK : Measurable K) (h : ℝ) (y : Fin k) :
    Measurable (kdeClassDensity m U D K h y) := by
  rw [kdeClassDensity_def]
  exact measurable_kdeEstimator (classIndices D y) (latentSamplePoint m U D) hK h

/-- Integrability of a single shifted-and-scaled kernel `z ↦ K (h⁻¹ • (z - w))` on
`EuclideanSpace ℝ (Fin r)` when `0 < h` and `K` is integrable with respect to `volume`. -/
theorem integrable_scaled_sub_kernel {r : ℕ} {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) (w : EuclideanSpace ℝ (Fin r)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ K (h⁻¹ • (z - w))) volume :=
  (hK.comp_smul (inv_ne_zero hh.ne')).comp_sub_right w

/-- Change-of-variables identity `∫ z, K (h⁻¹ • (z - w)) = h ^ r * ∫ u, K u` on
`EuclideanSpace ℝ (Fin r)` for `0 < h`. -/
theorem integral_scaled_sub_kernel {r : ℕ} (K : EuclideanSpace ℝ (Fin r) → ℝ)
    {h : ℝ} (hh : 0 < h) (w : EuclideanSpace ℝ (Fin r)) :
    (∫ z : EuclideanSpace ℝ (Fin r), K (h⁻¹ • (z - w))) =
      h ^ r * ∫ u : EuclideanSpace ℝ (Fin r), K u := by
  change (∫ z : EuclideanSpace ℝ (Fin r), (fun u ↦ K (h⁻¹ • u)) (z - w)) =
    h ^ r * ∫ u : EuclideanSpace ℝ (Fin r), K u
  rw [MeasureTheory.integral_sub_right_eq_self (fun u ↦ K (h⁻¹ • u)) w,
    volume.integral_comp_inv_smul_of_nonneg K hh.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- Nonnegativity of `kdeEstimator` when `K ≥ 0` and `0 ≤ h`. -/
theorem kdeEstimator_nonneg {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : ∀ u, 0 ≤ K u) {h : ℝ} (hh : 0 ≤ h) (z : EuclideanSpace ℝ (Fin r)) :
    0 ≤ kdeEstimator s pts K h z := by
  rw [kdeEstimator_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh r)))
    (Finset.sum_nonneg fun j _ ↦ hK _)

/-- Bochner integrability of `kdeEstimator` with respect to `volume` when `0 < h` and `K` is
integrable. -/
theorem integrable_kdeEstimator {r : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ι → EuclideanSpace ℝ (Fin r)) {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) :
    Integrable (kdeEstimator s pts K h) volume := by
  rw [kdeEstimator_def]
  exact (integrable_finsetSum s fun j _ ↦ integrable_scaled_sub_kernel hK hh (pts j)).const_mul _

/-- For a nonempty sample index set `s` and bandwidth `0 < h`, the Lebesgue integral of
`kdeEstimator s pts K h` equals `∫ u, K u`. -/
theorem integral_kdeEstimator {r : ℕ} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pts : ι → EuclideanSpace ℝ (Fin r)) {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) :
    (∫ z, kdeEstimator s pts K h z) = ∫ u, K u := by
  rw [kdeEstimator_def, integral_const_mul,
    integral_finsetSum s fun j _ ↦ integrable_scaled_sub_kernel hK hh (pts j)]
  simp_rw [integral_scaled_sub_kernel K hh]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hpow : h ^ r ≠ 0 := pow_ne_zero r hh.ne'
  field_simp

/-- Unit-mass normalization of `kdeEstimator` when `s` is nonempty, `0 < h`, and `∫ u, K u = 1`. -/
theorem integral_kdeEstimator_eq_one {r : ℕ} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pts : ι → EuclideanSpace ℝ (Fin r)) {K : EuclideanSpace ℝ (Fin r) → ℝ}
    (hK : Integrable K volume) (hK_one : (∫ u, K u) = 1) {h : ℝ} (hh : 0 < h) :
    (∫ z, kdeEstimator s pts K h z) = 1 := by
  rw [integral_kdeEstimator hs pts hK hh, hK_one]

/-- Nonnegativity of `kdeClassDensity` when `K ≥ 0` and `0 < h`. -/
theorem kdeClassDensity_nonneg {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    {K : EuclideanSpace ℝ (Fin r) → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ} (hh : 0 < h)
    (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) : 0 ≤ kdeClassDensity m U D K h y z := by
  rw [kdeClassDensity_def]
  exact kdeEstimator_nonneg (classIndices D y) (latentSamplePoint m U D) hK hh.le z

/-- Bochner integrability of `kdeClassDensity` when `K` is integrable and `0 < h`. -/
theorem integrable_kdeClassDensity {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    {K : EuclideanSpace ℝ (Fin r) → ℝ} (hK : Integrable K volume) {h : ℝ} (hh : 0 < h)
    (y : Fin k) : Integrable (kdeClassDensity m U D K h y) volume := by
  rw [kdeClassDensity_def]
  exact integrable_kdeEstimator (classIndices D y) (latentSamplePoint m U D) hK hh

/-- Unit normalization `∫ z, kdeClassDensity m U D K h y z = 1` when `0 < h`, `0 < classCount D y`,
and `K` is integrable with unit integral. -/
theorem integral_kdeClassDensity_eq_one {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    {K : EuclideanSpace ℝ (Fin r) → ℝ} (hK : Integrable K volume) (hK_one : (∫ u, K u) = 1)
    {h : ℝ} (hh : 0 < h) {y : Fin k} (hy : 0 < classCount D y) :
    (∫ z, kdeClassDensity m U D K h y z) = 1 := by
  rw [kdeClassDensity_def]
  exact integral_kdeEstimator_eq_one ((classIndices_nonempty_iff D y).mpr hy)
    (latentSamplePoint m U D) hK hK_one hh

/-- Combined basic properties of the class-conditional KDE: nonnegativity, integrability, and unit
mass over `EuclideanSpace ℝ (Fin r)`. -/
theorem kdeClassDensity_nonneg_and_integral_eq_one {q k r : ℕ} (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (D : LabeledDataset (surveyDim m) k)
    {K : EuclideanSpace ℝ (Fin r) → ℝ} (hK_nonneg : ∀ u, 0 ≤ K u) (hK_int : Integrable K volume)
    (hK_one : (∫ u, K u) = 1) {h : ℝ} (hh : 0 < h) {y : Fin k} (hy : 0 < classCount D y) :
    (∀ z, 0 ≤ kdeClassDensity m U D K h y z) ∧
      Integrable (kdeClassDensity m U D K h y) volume ∧
      (∫ z, kdeClassDensity m U D K h y z) = 1 :=
  ⟨kdeClassDensity_nonneg m U D hK_nonneg hh y,
    integrable_kdeClassDensity m U D hK_int hh y,
    integral_kdeClassDensity_eq_one m U D hK_int hK_one hh hy⟩

/-! ### Concrete Unit-Cube Indicator Kernel on `EuclideanSpace ℝ (Fin r)` -/

/-- Closed unit cube `[0, 1]^r` inside `EuclideanSpace ℝ (Fin r)`. -/
def unitCubeSet (r : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1)
/-- Unfolding lemma for `unitCubeSet`. -/
theorem unitCubeSet_def (r : ℕ) :
    unitCubeSet r = WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1) := by rfl
/-- Membership characterization for `unitCubeSet r`. -/
@[simp, grind =] theorem mem_unitCubeSet_iff {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    u ∈ unitCubeSet r ↔ ∀ i : Fin r, u.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [unitCubeSet_def, Pi.le_def, forall_and]

/-- `unitCubeSet r` is measurable in `EuclideanSpace ℝ (Fin r)`. -/
theorem measurableSet_unitCubeSet (r : ℕ) : MeasurableSet (unitCubeSet r) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (ι := Fin r)).measurable

/-- The Lebesgue volume of `unitCubeSet r` equals `1` in every dimension `r : ℕ`. -/
theorem volume_unitCubeSet (r : ℕ) : volume (unitCubeSet r) = 1 := by
  rw [unitCubeSet_def,
    (PiLp.volume_preserving_ofLp (ι := Fin r)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Concrete compactly supported indicator kernel `K(u) = 1_{[0, 1]^r}(u)` on
`EuclideanSpace ℝ (Fin r)`. -/
noncomputable def unitCubeKernel (r : ℕ) : EuclideanSpace ℝ (Fin r) → ℝ :=
  (unitCubeSet r).indicator (fun _ ↦ (1 : ℝ))
/-- Unfolding lemma for `unitCubeKernel`. -/
theorem unitCubeKernel_def (r : ℕ) :
    unitCubeKernel r = (unitCubeSet r).indicator (fun _ ↦ (1 : ℝ)) := by rfl
/-- Pointwise evaluation of `unitCubeKernel`. -/
@[simp, grind =] theorem unitCubeKernel_apply (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    unitCubeKernel r u = (unitCubeSet r).indicator (fun _ ↦ (1 : ℝ)) u := by rfl

/-- `unitCubeKernel r` is measurable for every `r : ℕ`. -/
theorem measurable_unitCubeKernel (r : ℕ) : Measurable (unitCubeKernel r) := by
  rw [unitCubeKernel_def]; exact measurable_const.indicator (measurableSet_unitCubeSet r)

/-- `unitCubeKernel r` is everywhere nonnegative for every `r : ℕ`. -/
theorem unitCubeKernel_nonneg (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    0 ≤ unitCubeKernel r u := by
  rw [unitCubeKernel_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u

/-- `unitCubeKernel r` is Bochner integrable with respect to `volume` for every `r : ℕ`. -/
theorem integrable_unitCubeKernel (r : ℕ) : Integrable (unitCubeKernel r) volume := by
  rw [unitCubeKernel_def, integrable_indicator_iff (measurableSet_unitCubeSet r)]
  exact integrableOn_const (by simp [volume_unitCubeSet])

/-- `unitCubeKernel r` has unit integral `∫ u, unitCubeKernel r u = 1` for every `r : ℕ`. -/
theorem integral_unitCubeKernel (r : ℕ) : (∫ u, unitCubeKernel r u) = 1 := by
  rw [unitCubeKernel_def, integral_indicator_const (1 : ℝ) (measurableSet_unitCubeSet r),
    Measure.real_def, volume_unitCubeSet, ENNReal.toReal_one, one_smul]

/-! ### Section 6.3: Empirical Class Priors, Posterior Scores, and MAP Classification -/

/-- Empirical class prior `π̂_y = n_y / n` of class `y` in dataset `D`. -/
noncomputable def empiricalPrior {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) : ℝ :=
  (classCount D y : ℝ) / (D.size : ℝ)
/-- Unfolding lemma for `empiricalPrior`. -/
theorem empiricalPrior_def {d k : ℕ} (D : LabeledDataset d k) :
    empiricalPrior D = fun y ↦ (classCount D y : ℝ) / (D.size : ℝ) := by rfl
/-- Pointwise evaluation of `empiricalPrior`. -/
@[simp, grind =] theorem empiricalPrior_apply {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    empiricalPrior D y = (classCount D y : ℝ) / (D.size : ℝ) := by rfl

/-- Empirical class priors are nonnegative. -/
theorem empiricalPrior_nonneg {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    0 ≤ empiricalPrior D y := by
  rw [empiricalPrior_apply]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Empirical class priors are at most `1`. -/
theorem empiricalPrior_le_one {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    empiricalPrior D y ≤ 1 := by
  rw [empiricalPrior_apply]
  rcases Nat.eq_zero_or_pos D.size with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (classCount_le_size D y))

/-- Strict positivity of `empiricalPrior D y` whenever `0 < classCount D y`. -/
theorem empiricalPrior_pos_of_classCount_pos {d k : ℕ} {D : LabeledDataset d k} {y : Fin k}
    (hy : 0 < classCount D y) : 0 < empiricalPrior D y := by
  have hn : 0 < D.size := lt_of_lt_of_le hy (classCount_le_size D y)
  rw [empiricalPrior_apply]; exact div_pos (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hn)

/-- Simplex normalization: for `0 < D.size`, the empirical class priors sum to `1`. -/
theorem sum_empiricalPrior {d k : ℕ} {D : LabeledDataset d k} (hn : 0 < D.size) :
    ∑ y : Fin k, empiricalPrior D y = 1 := by
  simp_rw [empiricalPrior_apply, ← Finset.sum_div, ← Nat.cast_sum, sum_classCount_eq_size]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- Unnormalized class posterior score `π_y * f(z | y)` at latent point `z`. -/
def posteriorScore {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  π y * f y z
/-- Unfolding lemma for `posteriorScore`. -/
theorem posteriorScore_def {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (y : Fin k) : posteriorScore π f y = fun z ↦ π y * f y z := by rfl
/-- Pointwise evaluation of `posteriorScore`. -/
@[simp, grind =] theorem posteriorScore_apply {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    posteriorScore π f y z = π y * f y z := by rfl

/-- Measurability of `posteriorScore π f y` when `f y` is measurable. -/
theorem measurable_posteriorScore {r k : ℕ} (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} {y : Fin k} (hf : Measurable (f y)) :
    Measurable (posteriorScore π f y) := by
  rw [posteriorScore_def]; exact hf.const_mul (π y)

/-- Maximum a posteriori (MAP) optimality predicate `yHat ∈ arg max_{1 ≤ y ≤ k} π_y f(z | y)`. -/
def IsMapLabel {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) : Prop :=
  ∀ y : Fin k, posteriorScore π f y z ≤ posteriorScore π f yHat z
/-- Unfolding lemma for `IsMapLabel`. -/
theorem isMapLabel_def {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMapLabel π f z yHat =
      (∀ y : Fin k, posteriorScore π f y z ≤ posteriorScore π f yHat z) := by rfl
/-- Characterization of `IsMapLabel`. -/
@[simp, grind =] theorem isMapLabel_iff {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMapLabel π f z yHat ↔
      ∀ y : Fin k, posteriorScore π f y z ≤ posteriorScore π f yHat z := by rfl

/-- Finite set of maximizing MAP labels at latent point `z`. -/
noncomputable def mapMaximizers {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun y : Fin k ↦ IsMapLabel π f z y)

/-- When `0 < k`, `mapMaximizers π f z` is nonempty at every latent point `z`. -/
theorem mapMaximizers_nonempty {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    (mapMaximizers π f z).Nonempty := by
  classical
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨yHat, _, hyHat⟩ :=
    Finset.exists_max_image Finset.univ (fun y ↦ posteriorScore π f y z) huniv
  refine ⟨yHat, ?_⟩
  simp only [mapMaximizers, Finset.mem_filter, Finset.mem_univ, true_and, isMapLabel_iff]
  exact fun y ↦ hyHat y (Finset.mem_univ y)

/-- Canonical MAP class selector `ŷ(z) ∈ Fin k` in latent space, breaking ties deterministically
by choosing the smallest maximizing index so measurability is preserved. -/
noncomputable def mapLabelLatent {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) : Fin k :=
  (mapMaximizers π f z).min' (mapMaximizers_nonempty hk π f z)
/-- Unfolding lemma for `mapLabelLatent`. -/
theorem mapLabelLatent_def {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) :
    mapLabelLatent hk π f =
      fun z ↦ (mapMaximizers π f z).min' (mapMaximizers_nonempty hk π f z) := by rfl

/-- `mapLabelLatent hk π f z` satisfies `IsMapLabel π f z` at every point `z`. -/
theorem isMapLabel_mapLabelLatent {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    IsMapLabel π f z (mapLabelLatent hk π f z) := by
  classical
  have hmem := Finset.min'_mem (mapMaximizers π f z) (mapMaximizers_nonempty hk π f z)
  simp only [mapMaximizers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

/-- Exact tie-breaking characterization of `mapLabelLatent`: `mapLabelLatent hk π f z = y` iff
`y` maximizes `posteriorScore π f · z` and strictly beats all smaller indices `y' < y`. -/
theorem mapLabelLatent_eq_iff {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (y : Fin k) :
    mapLabelLatent hk π f z = y ↔
      (∀ y' : Fin k, posteriorScore π f y' z ≤ posteriorScore π f y z) ∧
        ∀ y' : Fin k, y' < y → posteriorScore π f y' z < posteriorScore π f y z := by
  classical
  have hmem_iff : ∀ u : Fin k, u ∈ mapMaximizers π f z ↔
      ∀ y' : Fin k, posteriorScore π f y' z ≤ posteriorScore π f u z := fun u ↦ by
    simp [mapMaximizers]
  constructor
  · intro heq
    have hy_mem : y ∈ mapMaximizers π f z := by rw [← heq]; exact Finset.min'_mem _ _
    have hy_max := (hmem_iff y).mp hy_mem
    refine ⟨hy_max, fun y' hy' ↦ lt_of_le_of_ne (hy_max y') fun htie ↦ ?_⟩
    have hy'_mem : y' ∈ mapMaximizers π f z :=
      (hmem_iff y').mpr fun u ↦ (hy_max u).trans htie.symm.le
    have hle : y ≤ y' := by rw [← heq]; exact Finset.min'_le _ y' hy'_mem
    exact not_lt_of_ge hle hy'
  · rintro ⟨hy_max, hlt⟩
    refine le_antisymm (Finset.min'_le _ y ((hmem_iff y).mpr hy_max)) ?_
    refine Finset.le_min' _ _ y fun y' hy'_mem ↦ le_of_not_gt fun hy'lt ↦ ?_
    exact not_le_of_gt (hlt y' hy'lt) (((hmem_iff y').mp hy'_mem) y)

/-- If every class density `f y` is measurable, then `mapLabelLatent hk π f` is measurable. -/
theorem measurable_mapLabelLatent {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf : ∀ y : Fin k, Measurable (f y)) :
    Measurable (mapLabelLatent hk π f) := by
  refine measurable_to_countable' fun y ↦ ?_
  have hpre : mapLabelLatent hk π f ⁻¹' {y} =
      (⋂ y' : Fin k, {z | posteriorScore π f y' z ≤ posteriorScore π f y z}) ∩
        (⋂ y' : Fin k, ⋂ (_ : y' < y),
          {z | posteriorScore π f y' z < posteriorScore π f y z}) := by
    ext z; simp [mapLabelLatent_eq_iff]
  rw [hpre]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun y' ↦
      measurableSet_le (measurable_posteriorScore π (hf y')) (measurable_posteriorScore π (hf y)))
    (MeasurableSet.iInter fun y' ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_posteriorScore π (hf y')) (measurable_posteriorScore π (hf y)))

/-- One-hot MAP classifier in latent space `ℓ_{D̃_r}(z) = e_{ŷ(z)} ∈ ℝ^k`. -/
noncomputable def mapClassifyLatent {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) : Fin k → ℝ :=
  oneHot (mapLabelLatent hk π f z)
/-- Unfolding lemma for `mapClassifyLatent`. -/
theorem mapClassifyLatent_def {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) :
    mapClassifyLatent hk π f = fun z ↦ oneHot (mapLabelLatent hk π f z) := by rfl
/-- Entrywise evaluation of `mapClassifyLatent`. -/
@[simp, grind =] theorem mapClassifyLatent_apply {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (y : Fin k) :
    mapClassifyLatent hk π f z y = if y = mapLabelLatent hk π f z then 1 else 0 := by
  change oneHot (mapLabelLatent hk π f z) y = _; rw [oneHot_apply]

/-- `mapClassifyLatent` always outputs a valid one-hot label vector in `labelSpace k`. -/
theorem mapClassifyLatent_mem_labelSpace {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    mapClassifyLatent hk π f z ∈ labelSpace k := by
  rw [mem_labelSpace_iff]; exact ⟨mapLabelLatent hk π f z, rfl⟩

/-- Induced MAP class label `ŷ(π_r(x)) ∈ Fin k` on the original survey space. -/
noncomputable def mapLabelSurvey {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (x : Fin (surveyDim m) → ℝ) : Fin k :=
  mapLabelLatent hk π f (WithLp.toLp 2 (latentEmbed m U x))
/-- Unfolding lemma for `mapLabelSurvey`. -/
theorem mapLabelSurvey_def {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) :
    mapLabelSurvey hk m U π f =
      fun x ↦ mapLabelLatent hk π f (WithLp.toLp 2 (latentEmbed m U x)) := by rfl

/-- Induced one-hot MAP classifier `ℓ_D(x) := ℓ_{D̃_r}(π_r(x))` on the original survey space. -/
noncomputable def mapClassifySurvey {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (x : Fin (surveyDim m) → ℝ) : Fin k → ℝ :=
  mapClassifyLatent hk π f (WithLp.toLp 2 (latentEmbed m U x))
/-- Unfolding lemma for `mapClassifySurvey`. -/
theorem mapClassifySurvey_def {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) :
    mapClassifySurvey hk m U π f =
      fun x ↦ mapClassifyLatent hk π f (WithLp.toLp 2 (latentEmbed m U x)) := by rfl
/-- `mapClassifySurvey` equals `oneHot ∘ mapLabelSurvey`. -/
theorem mapClassifySurvey_eq_oneHot {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (x : Fin (surveyDim m) → ℝ) :
    mapClassifySurvey hk m U π f x = oneHot (mapLabelSurvey hk m U π f x) := by rfl
/-- Entrywise evaluation of `mapClassifySurvey`. -/
@[simp, grind =] theorem mapClassifySurvey_apply {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (x : Fin (surveyDim m) → ℝ) (y : Fin k) :
    mapClassifySurvey hk m U π f x y = if y = mapLabelSurvey hk m U π f x then 1 else 0 := by
  rw [mapClassifySurvey_eq_oneHot, oneHot_apply]

/-- `mapClassifySurvey` always outputs a valid one-hot label vector in `labelSpace k`. -/
theorem mapClassifySurvey_mem_labelSpace {q k r : ℕ} (hk : 0 < k) (m : Fin q → ℕ)
    (U : Matrix (Fin (surveyDim m)) (Fin r) ℝ) (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (x : Fin (surveyDim m) → ℝ) :
    mapClassifySurvey hk m U π f x ∈ labelSpace k :=
  mapClassifyLatent_mem_labelSpace hk π f (WithLp.toLp 2 (latentEmbed m U x))

/-! ### Uniform-Prior Maximum-Likelihood Equivalence and Log-Score Equivalence -/

/-- Maximum-likelihood class optimality predicate `yHat ∈ arg max_y f(z | y)`. -/
def IsMaxLikelihoodLabel {r k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) : Prop :=
  ∀ y : Fin k, f y z ≤ f yHat z
/-- Unfolding lemma for `IsMaxLikelihoodLabel`. -/
theorem isMaxLikelihoodLabel_def {r k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMaxLikelihoodLabel f z yHat = (∀ y : Fin k, f y z ≤ f yHat z) := by rfl
/-- Characterization of `IsMaxLikelihoodLabel`. -/
@[simp, grind =] theorem isMaxLikelihoodLabel_iff {r k : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMaxLikelihoodLabel f z yHat ↔ ∀ y : Fin k, f y z ≤ f yHat z := by rfl

/-- Under any constant positive class prior `π_y = c > 0`, the MAP decision rule coincides with
the maximum-likelihood rule. -/
theorem isMapLabel_iff_isMaxLikelihoodLabel_of_const_prior {r k : ℕ} {π : Fin k → ℝ}
    {c : ℝ} (hc : 0 < c) (hπ : ∀ y : Fin k, π y = c)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMapLabel π f z yHat ↔ IsMaxLikelihoodLabel f z yHat := by
  simp only [isMapLabel_iff, isMaxLikelihoodLabel_iff, posteriorScore_apply, hπ]
  exact forall_congr' fun y ↦ mul_le_mul_iff_right₀ hc

/-- Under the uniform prior `π_y = 1 / k` (`0 < k`), the MAP decision rule reduces to maximum
likelihood. -/
theorem isMapLabel_uniformPrior_iff_isMaxLikelihoodLabel {r k : ℕ} (hk : 0 < k)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsMapLabel (fun _ : Fin k ↦ (k : ℝ)⁻¹) f z yHat ↔ IsMaxLikelihoodLabel f z yHat :=
  isMapLabel_iff_isMaxLikelihoodLabel_of_const_prior (inv_pos.mpr (Nat.cast_pos.mpr hk))
    (fun _ ↦ rfl) f z yHat

/-- Log-posterior score `log π_y + log f(z | y)` used for numerically stable MAP evaluation. -/
noncomputable def logPosteriorScore {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  Real.log (π y) + Real.log (f y z)
/-- Unfolding lemma for `logPosteriorScore`. -/
theorem logPosteriorScore_def {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (y : Fin k) :
    logPosteriorScore π f y = fun z ↦ Real.log (π y) + Real.log (f y z) := by rfl
/-- Pointwise evaluation of `logPosteriorScore`. -/
@[simp, grind =] theorem logPosteriorScore_apply {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (y : Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    logPosteriorScore π f y z = Real.log (π y) + Real.log (f y z) := by rfl

/-- For nonzero prior and class density, `logPosteriorScore` equals `log (posteriorScore ...)`. -/
theorem logPosteriorScore_eq_log_posteriorScore {r k : ℕ} {π : Fin k → ℝ}
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} {y : Fin k} {z : EuclideanSpace ℝ (Fin r)}
    (hπ : π y ≠ 0) (hf : f y z ≠ 0) :
    logPosteriorScore π f y z = Real.log (posteriorScore π f y z) := by
  rw [logPosteriorScore_apply, posteriorScore_apply, Real.log_mul hπ hf]

/-- Log-score optimality predicate `yHat ∈ arg max_y (log π_y + log f(z | y))`. -/
def IsLogMapLabel {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) : Prop :=
  ∀ y : Fin k, logPosteriorScore π f y z ≤ logPosteriorScore π f yHat z
/-- Unfolding lemma for `IsLogMapLabel`. -/
theorem isLogMapLabel_def {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsLogMapLabel π f z yHat =
      (∀ y : Fin k, logPosteriorScore π f y z ≤ logPosteriorScore π f yHat z) := by rfl
/-- Characterization of `IsLogMapLabel`. -/
@[simp, grind =] theorem isLogMapLabel_iff {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (z : EuclideanSpace ℝ (Fin r)) (yHat : Fin k) :
    IsLogMapLabel π f z yHat ↔
      ∀ y : Fin k, logPosteriorScore π f y z ≤ logPosteriorScore π f yHat z := by rfl

/-- Equivalence between maximizing posterior scores and maximizing log-posterior scores when
priors and class densities at `z` are strictly positive. -/
theorem isMapLabel_iff_isLogMapLabel {r k : ℕ} {π : Fin k → ℝ}
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hπ : ∀ y : Fin k, 0 < π y) (hf : ∀ y : Fin k, 0 < f y z) (yHat : Fin k) :
    IsMapLabel π f z yHat ↔ IsLogMapLabel π f z yHat := by
  simp only [isMapLabel_iff, isLogMapLabel_iff]
  refine forall_congr' fun y ↦ ?_
  rw [logPosteriorScore_eq_log_posteriorScore (hπ y).ne' (hf y).ne',
    logPosteriorScore_eq_log_posteriorScore (hπ yHat).ne' (hf yHat).ne',
    posteriorScore_apply, posteriorScore_apply]
  exact (Real.log_le_log_iff (mul_pos (hπ y) (hf y)) (mul_pos (hπ yHat) (hf yHat))).symm

/-! ### Section 6.4: Bayes Decision Rule and Misclassification Risk Optimality -/

/-- Pointwise misclassification mass `∑_{y ≠ c(z)} π_y f(z | y)` of a decision rule `c` at `z`. -/
def pointwiseMisclassMass {r k : ℕ} (π : Fin k → ℝ) (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (c : EuclideanSpace ℝ (Fin r) → Fin k) (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ y : Fin k, if y = c z then 0 else posteriorScore π f y z
/-- Unfolding lemma for `pointwiseMisclassMass`. -/
theorem pointwiseMisclassMass_def {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k) :
    pointwiseMisclassMass π f c =
      fun z ↦ ∑ y : Fin k, if y = c z then 0 else posteriorScore π f y z := by rfl
/-- Pointwise evaluation of `pointwiseMisclassMass`. -/
@[simp, grind =] theorem pointwiseMisclassMass_apply {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k)
    (z : EuclideanSpace ℝ (Fin r)) :
    pointwiseMisclassMass π f c z =
      ∑ y : Fin k, if y = c z then 0 else posteriorScore π f y z := by rfl

/-- Decomposition of total posterior mass into correct-classification score and pointwise
misclassification mass: `pointwiseMisclassMass = (∑_y π_y f(z | y)) - π_{c(z)} f(z | c(z))`. -/
theorem pointwiseMisclassMass_eq_sum_sub {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (c : EuclideanSpace ℝ (Fin r) → Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    pointwiseMisclassMass π f c z =
      (∑ y : Fin k, posteriorScore π f y z) - posteriorScore π f (c z) z := by
  rw [pointwiseMisclassMass_apply]
  have hsplit := Finset.add_sum_erase Finset.univ (fun y ↦ posteriorScore π f y z)
    (Finset.mem_univ (c z))
  have herase : ∑ y ∈ Finset.univ.erase (c z), posteriorScore π f y z =
      ∑ y : Fin k, if y = c z then 0 else posteriorScore π f y z := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext y; simp
  linarith

/-- Pointwise posterior-mass optimality: any decision rule `c` achieves pointwise posterior score
at most that of any MAP rule `cStar`. -/
theorem posteriorScore_le_of_isMapLabel {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k)
    {cStar : EuclideanSpace ℝ (Fin r) → Fin k} (hcStar : ∀ z, IsMapLabel π f z (cStar z))
    (z : EuclideanSpace ℝ (Fin r)) :
    posteriorScore π f (c z) z ≤ posteriorScore π f (cStar z) z :=
  hcStar z (c z)

/-- Pointwise misclassification optimality: any MAP rule `cStar` achieves pointwise
misclassification mass at most that of any decision rule `c`. -/
theorem pointwiseMisclassMass_le_of_isMapLabel {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k)
    {cStar : EuclideanSpace ℝ (Fin r) → Fin k} (hcStar : ∀ z, IsMapLabel π f z (cStar z))
    (z : EuclideanSpace ℝ (Fin r)) :
    pointwiseMisclassMass π f cStar z ≤ pointwiseMisclassMass π f c z := by
  rw [pointwiseMisclassMass_eq_sum_sub, pointwiseMisclassMass_eq_sum_sub]
  linarith [posteriorScore_le_of_isMapLabel π f c hcStar z]

/-- Integrated correct-classification posterior mass `∫ z, π_{c(z)} f(z | c(z))` of a decision
rule `c`. -/
noncomputable def bayesAccuracy {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k) : ℝ :=
  ∫ z, posteriorScore π f (c z) z
/-- Unfolding lemma for `bayesAccuracy`. -/
theorem bayesAccuracy_def {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k) :
    bayesAccuracy π f c = ∫ z, posteriorScore π f (c z) z := by rfl

/-- Integrated Bayes misclassification risk `R(c) = ∫ z, ∑_{y ≠ c(z)} π_y f(z | y)` of a decision
rule `c`. -/
noncomputable def misclassificationRisk {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k) : ℝ :=
  ∫ z, pointwiseMisclassMass π f c z
/-- Unfolding lemma for `misclassificationRisk`. -/
theorem misclassificationRisk_def {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ) (c : EuclideanSpace ℝ (Fin r) → Fin k) :
    misclassificationRisk π f c = ∫ z, pointwiseMisclassMass π f c z := by rfl

private theorem posteriorScore_decision_eq_sum_indicator {r k : ℕ} (π : Fin k → ℝ)
    (f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ)
    (c : EuclideanSpace ℝ (Fin r) → Fin k) (z : EuclideanSpace ℝ (Fin r)) :
    posteriorScore π f (c z) z =
      ∑ y : Fin k, (c ⁻¹' {y}).indicator (posteriorScore π f y) z := by
  classical
  have hterm : ∀ y : Fin k, (c ⁻¹' {y}).indicator (posteriorScore π f y) z =
      if y = c z then posteriorScore π f y z else 0 := fun y ↦ by
    by_cases hy : y = c z
    · subst hy; simp
    · have hnot : z ∉ c ⁻¹' {y} := by simp [eq_comm, hy]
      simp [hy, Set.indicator_of_notMem hnot]
  simp_rw [hterm]; simp

/-- For any measurable decision rule `c` and integrable class densities `f y`, the selected
posterior score `z ↦ posteriorScore π f (c z) z` is Bochner integrable. -/
theorem integrable_posteriorScore_decision {r k : ℕ} (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf : ∀ y : Fin k, Integrable (f y) volume)
    {c : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) :
    Integrable (fun z ↦ posteriorScore π f (c z) z) volume := by
  rw [funext (posteriorScore_decision_eq_sum_indicator π f c)]
  refine integrable_finsetSum Finset.univ fun y _ ↦ ?_
  have hscore : Integrable (posteriorScore π f y) volume := by
    rw [posteriorScore_def]; exact (hf y).const_mul (π y)
  exact hscore.indicator (hc (measurableSet_singleton y))

/-- For any measurable decision rule `c` and integrable class densities `f y`,
`pointwiseMisclassMass π f c` is Bochner integrable. -/
theorem integrable_pointwiseMisclassMass {r k : ℕ} (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf : ∀ y : Fin k, Integrable (f y) volume)
    {c : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) :
    Integrable (pointwiseMisclassMass π f c) volume := by
  rw [funext (pointwiseMisclassMass_eq_sum_sub π f c)]
  have hscore : ∀ y : Fin k, Integrable (posteriorScore π f y) volume := fun y ↦ by
    rw [posteriorScore_def]; exact (hf y).const_mul (π y)
  exact (integrable_finsetSum Finset.univ fun y _ ↦ hscore y).sub
    (integrable_posteriorScore_decision π hf hc)

/-- When class priors sum to `1` and each class density integrates to `1`, the Bayes
misclassification risk equals `1 - bayesAccuracy π f c`. -/
theorem misclassificationRisk_eq_one_sub_bayesAccuracy {r k : ℕ} {π : Fin k → ℝ}
    (hπ_sum : ∑ y : Fin k, π y = 1)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf_int : ∀ y : Fin k, Integrable (f y) volume)
    (hf_one : ∀ y : Fin k, (∫ z, f y z) = 1)
    {c : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) :
    misclassificationRisk π f c = 1 - bayesAccuracy π f c := by
  rw [misclassificationRisk_def, bayesAccuracy_def,
    funext (pointwiseMisclassMass_eq_sum_sub π f c)]
  have hscore_int : ∀ y : Fin k, Integrable (posteriorScore π f y) volume := fun y ↦ by
    rw [posteriorScore_def]; exact (hf_int y).const_mul (π y)
  have hsum_int : Integrable (fun z ↦ ∑ y : Fin k, posteriorScore π f y z) volume :=
    integrable_finsetSum Finset.univ fun y _ ↦ hscore_int y
  rw [integral_sub hsum_int (integrable_posteriorScore_decision π hf_int hc),
    integral_finsetSum Finset.univ fun y _ ↦ hscore_int y]
  have htotal : (∑ y : Fin k, ∫ z, posteriorScore π f y z) = 1 := by
    simp_rw [posteriorScore_apply, integral_const_mul, hf_one, mul_one]; exact hπ_sum
  rw [htotal]

/-- Integrated posterior-mass optimality: any measurable decision rule `c` achieves integrated
posterior mass `bayesAccuracy π f c` at most that of any measurable MAP rule `cStar`. -/
theorem bayesAccuracy_le_of_isMapLabel {r k : ℕ} (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf_int : ∀ y : Fin k, Integrable (f y) volume)
    {c cStar : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) (hcStar : Measurable cStar)
    (hmap : ∀ z, IsMapLabel π f z (cStar z)) :
    bayesAccuracy π f c ≤ bayesAccuracy π f cStar := by
  rw [bayesAccuracy_def, bayesAccuracy_def]
  exact integral_mono (integrable_posteriorScore_decision π hf_int hc)
    (integrable_posteriorScore_decision π hf_int hcStar)
    (posteriorScore_le_of_isMapLabel π f c hmap)

/-- Bayes risk optimality: any measurable MAP decision rule `cStar` minimizes the integrated
misclassification risk among all measurable decision rules `c`. -/
theorem misclassificationRisk_le_of_isMapLabel {r k : ℕ} (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf_int : ∀ y : Fin k, Integrable (f y) volume)
    {c cStar : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) (hcStar : Measurable cStar)
    (hmap : ∀ z, IsMapLabel π f z (cStar z)) :
    misclassificationRisk π f cStar ≤ misclassificationRisk π f c := by
  rw [misclassificationRisk_def, misclassificationRisk_def]
  exact integral_mono (integrable_pointwiseMisclassMass π hf_int hcStar)
    (integrable_pointwiseMisclassMass π hf_int hc)
    (pointwiseMisclassMass_le_of_isMapLabel π f c hmap)

/-- The canonical measurable selector `mapLabelLatent hk π f` minimizes `misclassificationRisk`
over all measurable decision rules `c : EuclideanSpace ℝ (Fin r) → Fin k`. -/
theorem misclassificationRisk_mapLabelLatent_le {r k : ℕ} (hk : 0 < k) (π : Fin k → ℝ)
    {f : Fin k → EuclideanSpace ℝ (Fin r) → ℝ} (hf_meas : ∀ y : Fin k, Measurable (f y))
    (hf_int : ∀ y : Fin k, Integrable (f y) volume)
    {c : EuclideanSpace ℝ (Fin r) → Fin k} (hc : Measurable c) :
    misclassificationRisk π f (mapLabelLatent hk π f) ≤ misclassificationRisk π f c :=
  misclassificationRisk_le_of_isMapLabel π hf_int hc (measurable_mapLabelLatent hk π hf_meas)
    (isMapLabel_mapLabelLatent hk π f)

/-! ### Joint Intended-Domain Non-Vacuity Witness (`r = 2`, `sampleWitnessDataset`) -/

/-- Rank-2 top-eigenvector basis `U_2 ∈ ℝ^{4 × 2}` on `sampleWitnessDataset`. -/
noncomputable def kdeWitnessBasis : Matrix (Fin (surveyDim binarySurveyDims)) (Fin 2) ℝ :=
  dmmTopEigenvectors sampleWitnessDataset 2 (by decide)
/-- Unfolding lemma for `kdeWitnessBasis`. -/
theorem kdeWitnessBasis_def :
    kdeWitnessBasis = dmmTopEigenvectors sampleWitnessDataset 2 (by decide) := by rfl

/-- Concrete 2D unit-cube indicator kernel `K : EuclideanSpace ℝ (Fin 2) → ℝ` for the witness. -/
noncomputable def kdeWitnessKernel : EuclideanSpace ℝ (Fin 2) → ℝ :=
  unitCubeKernel 2
/-- Unfolding lemma for `kdeWitnessKernel`. -/
theorem kdeWitnessKernel_def : kdeWitnessKernel = unitCubeKernel 2 := by rfl

/-- Witness class-conditional KDE on `sampleWitnessDataset` at `r = 2` and bandwidth `h = 1`. -/
noncomputable def kdeWitnessClassDensity : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  kdeClassDensity binarySurveyDims kdeWitnessBasis sampleWitnessDataset kdeWitnessKernel 1
/-- Unfolding lemma for `kdeWitnessClassDensity`. -/
theorem kdeWitnessClassDensity_def :
    kdeWitnessClassDensity =
      kdeClassDensity binarySurveyDims kdeWitnessBasis sampleWitnessDataset kdeWitnessKernel 1 := by
  rfl

private theorem kdeWitness_classCount_eq_one (y : Fin 2) :
    classCount sampleWitnessDataset y = 1 := by
  rw [← card_classIndices_eq_classCount, classIndices_def]
  fin_cases y <;> decide

/-- Joint non-vacuity witness on `sampleWitnessDataset` (`d = 4`, `k = 2`, `r = 2`,
`K = unitCubeKernel 2`, `h = 1`): both classes are nonempty (`classCount = 1`) with uniform
empirical priors `1 / 2` summing to `1`, both latent clouds lie in the closed unit ball, both
class-conditional KDEs are nonnegative, integrable, and integrate to `1`, the survey MAP
classifier takes values in `labelSpace 2`, and `mapLabelLatent` minimizes Bayes misclassification
risk over all measurable decision rules. -/
theorem kde_witness_joint_nonvacuity :
    (∀ y : Fin 2, classCount sampleWitnessDataset y = 1) ∧
      (∀ y : Fin 2, empiricalPrior sampleWitnessDataset y = 1 / 2) ∧
      (∑ y : Fin 2, empiricalPrior sampleWitnessDataset y = 1) ∧
      (∀ (y : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        z ∈ latentCloudSet binarySurveyDims kdeWitnessBasis sampleWitnessDataset y → ‖z‖ ≤ 1) ∧
      (∀ y : Fin 2,
        (∀ z, 0 ≤ kdeWitnessClassDensity y z) ∧
          Integrable (kdeWitnessClassDensity y) volume ∧
          (∫ z, kdeWitnessClassDensity y z) = 1) ∧
      (∀ x : Fin (surveyDim binarySurveyDims) → ℝ,
        mapClassifySurvey (by decide : 0 < 2) binarySurveyDims kdeWitnessBasis
          (empiricalPrior sampleWitnessDataset) kdeWitnessClassDensity x ∈ labelSpace 2) ∧
      (∀ (c : EuclideanSpace ℝ (Fin 2) → Fin 2), Measurable c →
        misclassificationRisk (empiricalPrior sampleWitnessDataset) kdeWitnessClassDensity
            (mapLabelLatent (by decide : 0 < 2) (empiricalPrior sampleWitnessDataset)
              kdeWitnessClassDensity) ≤
          misclassificationRisk (empiricalPrior sampleWitnessDataset)
            kdeWitnessClassDensity c) := by
  have hvalid : sampleWitnessDataset.ValidSurvey binarySurveyDims :=
    sampleWitnessDataset_valid_and_density.1
  have hU : kdeWitnessBasis.IsOrthonormalCols := by
    rw [kdeWitnessBasis_def]
    exact dmmTopEigenvectors_isOrthonormalCols sampleWitnessDataset 2 (by decide)
  have hcc : ∀ y : Fin 2, classCount sampleWitnessDataset y = 1 := kdeWitness_classCount_eq_one
  have hsize : sampleWitnessDataset.size = 2 := rfl
  have hprior : ∀ y : Fin 2, empiricalPrior sampleWitnessDataset y = 1 / 2 := fun y ↦ by
    rw [empiricalPrior_apply, hcc y, hsize]; norm_num
  have hsum_prior : ∑ y : Fin 2, empiricalPrior sampleWitnessDataset y = 1 :=
    sum_empiricalPrior (D := sampleWitnessDataset) (by decide)
  have hK_meas : Measurable kdeWitnessKernel := by
    rw [kdeWitnessKernel_def]; exact measurable_unitCubeKernel 2
  have hK_nonneg : ∀ u, 0 ≤ kdeWitnessKernel u := by
    rw [kdeWitnessKernel_def]; exact unitCubeKernel_nonneg 2
  have hK_int : Integrable kdeWitnessKernel volume := by
    rw [kdeWitnessKernel_def]; exact integrable_unitCubeKernel 2
  have hK_one : (∫ u, kdeWitnessKernel u) = 1 := by
    rw [kdeWitnessKernel_def]; exact integral_unitCubeKernel 2
  have hkde : ∀ y : Fin 2,
      (∀ z, 0 ≤ kdeWitnessClassDensity y z) ∧
        Integrable (kdeWitnessClassDensity y) volume ∧
        (∫ z, kdeWitnessClassDensity y z) = 1 := fun y ↦ by
    rw [kdeWitnessClassDensity_def]
    have hy : 0 < classCount sampleWitnessDataset y := by rw [hcc y]; decide
    exact kdeClassDensity_nonneg_and_integral_eq_one binarySurveyDims kdeWitnessBasis
      sampleWitnessDataset hK_nonneg hK_int hK_one zero_lt_one hy
  have hf_meas : ∀ y : Fin 2, Measurable (kdeWitnessClassDensity y) := fun y ↦ by
    rw [kdeWitnessClassDensity_def]
    exact measurable_kdeClassDensity binarySurveyDims kdeWitnessBasis sampleWitnessDataset
      hK_meas 1 y
  refine ⟨hcc, hprior, hsum_prior,
    fun y z hz ↦ norm_le_one_of_mem_latentCloudSet hU hvalid hz,
    hkde,
    fun x ↦ mapClassifySurvey_mem_labelSpace (by decide : 0 < 2) binarySurveyDims kdeWitnessBasis
      (empiricalPrior sampleWitnessDataset) kdeWitnessClassDensity x,
    fun c hc ↦ misclassificationRisk_mapLabelLatent_le (by decide : 0 < 2)
      (empiricalPrior sampleWitnessDataset) hf_meas (fun y ↦ (hkde y).2.1) hc⟩

end Papers.arxiv_2603_01975
