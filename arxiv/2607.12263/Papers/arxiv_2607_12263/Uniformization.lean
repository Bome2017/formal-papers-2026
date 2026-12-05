module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.LowerOrthantVC
public import Mathlib.Probability.CDF
import TauCeti.Probability.Quantile

/-!
# Unit Cube, Anchored Boxes, and Randomized Integral Transform Uniformization

This module formalizes the unit cube `[0, 1]^d`, anchored boxes `[0, t_1] × ⋯ × [0, t_d]`,
marginal cumulative distribution functions and lower quantiles, and the multivariate randomized
probability integral transform (both under strictly increasing marginal CDFs and almost surely
for arbitrary Borel probability measures on `[0, 1]^d`).

## Main declarations

* `Papers.arxiv_2607_12263.unitCube`, `Papers.arxiv_2607_12263.anchoredBox`,
  `Papers.arxiv_2607_12263.anchoredBoxes`: the unit cube `[0, 1]^d` and anchored boxes
  `[0, t_1] × ⋯ × [0, t_d]`.
* `Papers.arxiv_2607_12263.marginalCdf`, `Papers.arxiv_2607_12263.marginalCdfLeft`,
  `Papers.arxiv_2607_12263.marginalQuantile`,
  `Papers.arxiv_2607_12263.randomizedIntegralTransform`: marginal cumulative distribution
  functions, left limits, lower quantiles, and the coordinatewise randomized integral transform.
* `Papers.arxiv_2607_12263.uniformization_of_strictMono`: when a Borel probability measure on
  `[0, 1]^d` has strictly increasing marginal CDFs on `[0, 1]`, the randomized integral transform
  produces uniform `[0, 1]` marginals and preserves membership in every anchored box.
* `Papers.arxiv_2607_12263.uniformization_general_ae_anchoredBox_iff`: for an arbitrary Borel
  probability measure on `[0, 1]^d` (without strict monotonicity), the randomized integral
  transform produces uniform `[0, 1]` marginals and almost surely preserves membership in every
  anchored box simultaneously across all `t : Fin d → ℝ`.

## Source correspondence

* `main.tex`:
  `\label{lem:uniformization}`, `\eqref{eq: anchored box}`, and `\eqref{eq: integral transform}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

/-! ### 1. Unit Cube and Anchored Boxes -/

section AnchoredBoxes

/-- The closed `d`-dimensional unit cube `[0, 1]^d ⊆ Fin d → ℝ`. -/
@[expose] def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1

/-- Definitional expansion of `unitCube`. -/
lemma unitCube_def (d : ℕ) : unitCube d = Set.univ.pi fun _ ↦ Set.Icc 0 1 := rfl

/-- Coordinatewise membership characterization for `unitCube`. -/
@[grind =] theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := by
  simp only [unitCube_def, Set.mem_univ_pi, Set.mem_Icc]

/-- `unitCube d` is closed in `Fin d → ℝ`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- `unitCube d` is Borel measurable in `Fin d → ℝ`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- The closed anchored box `[0, t_0] × ⋯ × [0, t_{d-1}] ⊆ Fin d → ℝ`. -/
@[expose] def anchoredBox {d : ℕ} (t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc 0 (t j)

/-- Definitional expansion of `anchoredBox`. -/
lemma anchoredBox_def {d : ℕ} (t : Fin d → ℝ) :
    anchoredBox t = Set.univ.pi fun j ↦ Set.Icc 0 (t j) := rfl

/-- Coordinatewise membership characterization for `anchoredBox`. -/
@[grind =] theorem mem_anchoredBox_iff {d : ℕ} {t x : Fin d → ℝ} :
    x ∈ anchoredBox t ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ t j := by
  simp only [anchoredBox_def, Set.mem_univ_pi, Set.mem_Icc]

/-- Every `anchoredBox t` is closed in `Fin d → ℝ`. -/
theorem isClosed_anchoredBox {d : ℕ} (t : Fin d → ℝ) : IsClosed (anchoredBox t) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every `anchoredBox t` is Borel measurable in `Fin d → ℝ`. -/
theorem measurableSet_anchoredBox {d : ℕ} (t : Fin d → ℝ) : MeasurableSet (anchoredBox t) :=
  (isClosed_anchoredBox t).measurableSet

/-- When `t j ≤ 1` for every coordinate `j`, `anchoredBox t` is a subset of `unitCube d`. -/
theorem anchoredBox_subset_unitCube {d : ℕ} {t : Fin d → ℝ} (ht : ∀ j : Fin d, t j ≤ 1) :
    anchoredBox t ⊆ unitCube d := fun _ hx ↦
  mem_unitCube_iff.mpr fun j ↦ ⟨(mem_anchoredBox_iff.mp hx j).1,
    (mem_anchoredBox_iff.mp hx j).2.trans (ht j)⟩

/-- When `t j ≤ 1` for every coordinate `j`, `anchoredBox t` equals
`ProbabilityTheory.piLowerOrthant t ∩ unitCube d`. -/
theorem anchoredBox_eq_lowerOrthant_inter_unitCube {d : ℕ} {t : Fin d → ℝ}
    (ht : ∀ j : Fin d, t j ≤ 1) :
    anchoredBox t = ProbabilityTheory.piLowerOrthant t ∩ unitCube d := by
  ext x
  simp only [mem_anchoredBox_iff, Set.mem_inter_iff, ProbabilityTheory.mem_piLowerOrthant_iff,
    mem_unitCube_iff]
  exact ⟨fun hx ↦ ⟨fun j ↦ (hx j).2, fun j ↦ ⟨(hx j).1, (hx j).2.trans (ht j)⟩⟩,
    fun ⟨hlo, hcu⟩ j ↦ ⟨(hcu j).1, hlo j⟩⟩

/-- For any `t : Fin d → ℝ`, `ProbabilityTheory.piLowerOrthant t ∩ unitCube d` equals the anchored
box with coordinatewise clamped upper corner `fun j ↦ min (t j) 1`. -/
theorem anchoredBox_min_one_eq_lowerOrthant_inter_unitCube {d : ℕ} (t : Fin d → ℝ) :
    anchoredBox (fun j ↦ min (t j) 1) = ProbabilityTheory.piLowerOrthant t ∩ unitCube d := by
  ext x
  simp only [mem_anchoredBox_iff, le_min_iff, Set.mem_inter_iff,
    ProbabilityTheory.mem_piLowerOrthant_iff, mem_unitCube_iff]
  exact ⟨fun hx ↦ ⟨fun j ↦ (hx j).2.1, fun j ↦ ⟨(hx j).1, (hx j).2.2⟩⟩,
    fun ⟨hlo, hcu⟩ j ↦ ⟨(hcu j).1, hlo j, (hcu j).2⟩⟩

/-- Inside `unitCube d`, membership in `anchoredBox t` agrees with membership in the clamped
anchored box `anchoredBox (fun j ↦ min (t j) 1)`. -/
theorem mem_anchoredBox_iff_mem_anchoredBox_min_one {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) (t : Fin d → ℝ) :
    x ∈ anchoredBox t ↔ x ∈ anchoredBox (fun j ↦ min (t j) 1) := by
  rw [anchoredBox_min_one_eq_lowerOrthant_inter_unitCube]
  simp only [mem_anchoredBox_iff, Set.mem_inter_iff, ProbabilityTheory.mem_piLowerOrthant_iff,
    mem_unitCube_iff] at hx ⊢
  exact ⟨fun h ↦ ⟨fun j ↦ (h j).2, hx⟩, fun h j ↦ ⟨(hx j).1, h.1 j⟩⟩

/-- Family of all closed anchored boxes `[0, t_0] × ⋯ × [0, t_{d-1}]` in `Fin d → ℝ`. -/
@[expose] def anchoredBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) := Set.range (anchoredBox (d := d))

/-- Membership characterization for `anchoredBoxes d`. -/
@[grind =] theorem mem_anchoredBoxes_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ anchoredBoxes d ↔ ∃ t : Fin d → ℝ, anchoredBox t = B := Iff.rfl

/-- Every set in `anchoredBoxes d` is Borel measurable. -/
theorem measurableSet_of_mem_anchoredBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ anchoredBoxes d) : MeasurableSet B := by
  obtain ⟨t, rfl⟩ := mem_anchoredBoxes_iff.mp hB
  exact measurableSet_anchoredBox t

end AnchoredBoxes

/-! ### 2. Marginal CDFs, Left Limits, Quantiles, and Randomized Integral Transform -/

section Uniformization

/-- The `k`-th marginal cumulative distribution function `x ↦ μ.real {z | z k ≤ x}` of a measure
`μ` on `Fin d → ℝ`. -/
@[expose] noncomputable def marginalCdf {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (x : ℝ) :
    ℝ :=
  μ.real {z : Fin d → ℝ | z k ≤ x}

/-- Definitional expansion of `marginalCdf`. -/
lemma marginalCdf_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (x : ℝ) :
    marginalCdf μ k x = μ.real {z : Fin d → ℝ | z k ≤ x} := rfl

/-- The left limit `x ↦ μ.real {z | z k < x}` of the `k`-th marginal CDF of `μ`. -/
@[expose] noncomputable def marginalCdfLeft {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d)
    (x : ℝ) : ℝ :=
  μ.real {z : Fin d → ℝ | z k < x}

/-- Definitional expansion of `marginalCdfLeft`. -/
lemma marginalCdfLeft_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (x : ℝ) :
    marginalCdfLeft μ k x = μ.real {z : Fin d → ℝ | z k < x} := rfl

/-- The lower quantile function `w ↦ sInf {x ∈ [0, 1] | w ≤ marginalCdf μ k x}` of the `k`-th
marginal on `[0, 1]`. -/
@[expose] noncomputable def marginalQuantile {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d)
    (w : ℝ) : ℝ :=
  sInf {x ∈ Set.Icc (0 : ℝ) 1 | w ≤ marginalCdf μ k x}

/-- Definitional expansion of `marginalQuantile`. -/
lemma marginalQuantile_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (w : ℝ) :
    marginalQuantile μ k w = sInf {x ∈ Set.Icc (0 : ℝ) 1 | w ≤ marginalCdf μ k x} := rfl

/-- Coordinatewise randomized probability integral transform
`k ↦ u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k)`. -/
@[expose] noncomputable def randomizedIntegralTransform {d : ℕ} (μ : Measure (Fin d → ℝ))
    (x u : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k)

/-- Coordinatewise evaluation of `randomizedIntegralTransform`. -/
@[grind =] theorem randomizedIntegralTransform_apply {d : ℕ} (μ : Measure (Fin d → ℝ))
    (x u : Fin d → ℝ) (k : Fin d) :
    randomizedIntegralTransform μ x u k =
      u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k) := rfl

/-- For a probability measure `μ`, `marginalCdf μ k x` coincides with
`ProbabilityTheory.cdf (μ.map (fun z ↦ z k)) x`. -/
theorem marginalCdf_eq_cdf_map {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (k : Fin d) (x : ℝ) :
    marginalCdf μ k x = ProbabilityTheory.cdf (μ.map fun z ↦ z k) x := by
  have hprob : IsProbabilityMeasure (μ.map fun z : Fin d → ℝ ↦ z k) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr ‹_›
  have hpre : {z : Fin d → ℝ | z k ≤ x} = (fun z : Fin d → ℝ ↦ z k) ⁻¹' Set.Iic x := rfl
  rw [marginalCdf_def, ProbabilityTheory.cdf_eq_real, measureReal_def, hpre,
    ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iic, ← measureReal_def]

/-- `marginalCdfLeft μ k x` coincides with `(μ.map (fun z ↦ z k)).real (Set.Iio x)`. -/
theorem marginalCdfLeft_eq_measureReal_Iio_map {d : ℕ} (μ : Measure (Fin d → ℝ))
    (k : Fin d) (x : ℝ) :
    marginalCdfLeft μ k x = (μ.map fun z ↦ z k).real (Set.Iio x) := by
  have hpre : {z : Fin d → ℝ | z k < x} = (fun z : Fin d → ℝ ↦ z k) ⁻¹' Set.Iio x := rfl
  rw [marginalCdfLeft_def, measureReal_def, hpre,
    ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iio, ← measureReal_def]

/-- `marginalCdf μ k x` is nonnegative. -/
theorem marginalCdf_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (x : ℝ) :
    0 ≤ marginalCdf μ k x := measureReal_nonneg

/-- For a probability measure `μ`, `marginalCdf μ k x ≤ 1`. -/
theorem marginalCdf_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (k : Fin d) (x : ℝ) : marginalCdf μ k x ≤ 1 := measureReal_le_one

/-- `marginalCdf μ k` is monotone. -/
theorem monotone_marginalCdf {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (k : Fin d) :
    Monotone (marginalCdf μ k) := fun _ _ hxy ↦
  measureReal_mono (fun _ hz ↦ le_trans hz hxy)

/-- `marginalCdfLeft μ k x` is nonnegative. -/
theorem marginalCdfLeft_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : Fin d) (x : ℝ) :
    0 ≤ marginalCdfLeft μ k x := measureReal_nonneg

/-- `marginalCdfLeft μ k x ≤ marginalCdf μ k x`. -/
theorem marginalCdfLeft_le_marginalCdf {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (k : Fin d) (x : ℝ) : marginalCdfLeft μ k x ≤ marginalCdf μ k x :=
  measureReal_mono fun _ (hz : _ < x) ↦ le_of_lt hz

/-- `marginalCdfLeft μ k` is monotone. -/
theorem monotone_marginalCdfLeft {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (k : Fin d) : Monotone (marginalCdfLeft μ k) := fun _ _ hxy ↦
  measureReal_mono (fun _ hz ↦ lt_of_lt_of_le hz hxy)

/-- If `μ` is supported on `unitCube d`, then `marginalCdf μ k x = 0` for `x < 0`. -/
theorem marginalCdf_eq_zero_of_lt_zero {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hsupp : μ (unitCube d)ᶜ = 0) (k : Fin d) {x : ℝ} (hx : x < 0) :
    marginalCdf μ k x = 0 := by
  rw [marginalCdf_def, measureReal_def]
  have hsub : {z : Fin d → ℝ | z k ≤ x} ⊆ (unitCube d)ᶜ := fun z (hz : z k ≤ x) hzu ↦
    not_le_of_gt hx ((mem_unitCube_iff.mp hzu k).1.trans hz)
  rw [measure_mono_null hsub hsupp, ENNReal.toReal_zero]

/-- If `μ` is a probability measure supported on `unitCube d`, then `marginalCdf μ k x = 1`
for `1 ≤ x`. -/
theorem marginalCdf_eq_one_of_one_le {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ (unitCube d)ᶜ = 0) (k : Fin d) {x : ℝ} (hx : 1 ≤ x) :
    marginalCdf μ k x = 1 := by
  rw [marginalCdf_def, ← probReal_univ (μ := μ)]
  refine measureReal_congr (Filter.eventuallyEqSet_univ.mpr ?_)
  filter_upwards [compl_mem_ae_iff.mpr hsupp] with z hz
  rw [compl_compl, mem_unitCube_iff] at hz
  exact (hz k).2.trans hx

/-- For a probability measure `μ` supported on `unitCube d` and `w ≤ 1`,
`marginalQuantile μ k w ∈ Set.Icc 0 1`. -/
theorem marginalQuantile_mem_Icc {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ (unitCube d)ᶜ = 0) (k : Fin d) {w : ℝ} (hw : w ≤ 1) :
    marginalQuantile μ k w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [marginalQuantile_def]
  set S : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | w ≤ marginalCdf μ k x}
  have h1 : (1 : ℝ) ∈ S :=
    ⟨⟨zero_le_one, le_rfl⟩, hw.trans_eq (marginalCdf_eq_one_of_one_le hsupp k le_rfl).symm⟩
  exact ⟨le_csInf ⟨1, h1⟩ fun _ hx ↦ hx.1.1, csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ h1⟩

/-- Galois characterization of `marginalQuantile`: for a probability measure `μ` supported on
`unitCube d`, `w ≤ 1`, and `x ∈ Set.Icc 0 1`,
`marginalQuantile μ k w ≤ x ↔ w ≤ marginalCdf μ k x`. -/
theorem marginalQuantile_le_iff {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ (unitCube d)ᶜ = 0) (k : Fin d) {w x : ℝ} (hw : w ≤ 1) (hx : x ∈ Set.Icc 0 1) :
    marginalQuantile μ k w ≤ x ↔ w ≤ marginalCdf μ k x := by
  rw [marginalQuantile_def]
  set S : Set ℝ := {y ∈ Set.Icc (0 : ℝ) 1 | w ≤ marginalCdf μ k y}
  have h1 : (1 : ℝ) ∈ S :=
    ⟨⟨zero_le_one, le_rfl⟩, hw.trans_eq (marginalCdf_eq_one_of_one_le hsupp k le_rfl).symm⟩
  rcases le_or_gt w 0 with hw0 | hw0
  · have hS : S = Set.Icc (0 : ℝ) 1 := by
      ext y; simp only [S, Set.mem_sep_iff, and_iff_left_iff_imp]
      exact fun _ ↦ hw0.trans (marginalCdf_nonneg μ k y)
    rw [hS, csInf_Icc zero_le_one]
    exact iff_of_true hx.1 (hw0.trans (marginalCdf_nonneg μ k x))
  · refine ⟨fun hqx ↦ ?_, fun hwx ↦ csInf_le ⟨0, fun _ hy ↦ hy.1.1⟩ ⟨hx, hwx⟩⟩
    have hprob : IsProbabilityMeasure (μ.map fun z : Fin d → ℝ ↦ z k) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr ‹_›
    have key : ∀ r : Set.Ioi x,
        w ≤ ProbabilityTheory.cdf (μ.map fun z : Fin d → ℝ ↦ z k) r := by
      rintro ⟨r, hr⟩
      obtain ⟨y, hyS, hyr⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ (lt_of_le_of_lt hqx hr)
      rw [← marginalCdf_eq_cdf_map]
      exact hyS.2.trans (monotone_marginalCdf μ k hyr.le)
    have hinf := le_ciInf key
    rwa [StieltjesFunction.iInf_Ioi_eq, ← marginalCdf_eq_cdf_map] at hinf

/-- Strict inequality characterization of `marginalQuantile`: for `w ≤ 1` and `x ∈ Set.Icc 0 1`,
`x < marginalQuantile μ k w ↔ marginalCdf μ k x < w`. -/
theorem lt_marginalQuantile_iff {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ (unitCube d)ᶜ = 0) (k : Fin d) {w x : ℝ} (hw : w ≤ 1) (hx : x ∈ Set.Icc 0 1) :
    x < marginalQuantile μ k w ↔ marginalCdf μ k x < w := by
  simpa only [not_le] using (marginalQuantile_le_iff hsupp k hw hx).not

/-- For any probability measure `μ` and `x, u ∈ unitCube d`, the randomized integral transform
`randomizedIntegralTransform μ x u` lies in `unitCube d`. -/
theorem randomizedIntegralTransform_mem_unitCube {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] {x u : Fin d → ℝ} (hu : u ∈ unitCube d) :
    randomizedIntegralTransform μ x u ∈ unitCube d := by
  rw [mem_unitCube_iff] at hu ⊢
  intro k
  obtain ⟨hu0, hu1⟩ := hu k
  have hle := marginalCdfLeft_le_marginalCdf μ k (x k)
  refine ⟨add_nonneg (mul_nonneg hu0 (marginalCdf_nonneg μ k (x k)))
    (mul_nonneg (sub_nonneg.mpr hu1) (marginalCdfLeft_nonneg μ k (x k))), ?_⟩
  calc u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k)
      ≤ u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdf μ k (x k) := by gcongr
    _ = marginalCdf μ k (x k) := by ring
    _ ≤ 1 := marginalCdf_le_one μ k (x k)

/-- Each coordinate of `randomizedIntegralTransform μ` is jointly measurable on
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem measurable_randomizedIntegralTransform_coord {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (k : Fin d) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 k := by
  have hx : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have hu : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  exact (hu.mul ((monotone_marginalCdf μ k).measurable.comp hx)).add
    ((measurable_const.sub hu).mul ((monotone_marginalCdfLeft μ k).measurable.comp hx))

/-- `randomizedIntegralTransform μ` is jointly measurable on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem measurable_randomizedIntegralTransform {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 :=
  Measurable.of_eval fun k ↦ measurable_randomizedIntegralTransform_coord μ k

private lemma volume_real_Icc_inter_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic a) = a := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans ha1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]

private lemma map_randomizedIntegralTransform_coord_Iic_of_Ioo {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (k : Fin d)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real
      {p : (Fin d → ℝ) × (Fin d → ℝ) | randomizedIntegralTransform μ p.1 p.2 k ≤ w} = w := by
  let U₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU₁ : IsProbabilityMeasure U₁ := ⟨by simp [U₁]⟩
  let Ud : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ U₁
  let proj : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × ℝ := fun p ↦ (p.1, p.2 k)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have hproj : Ud.map (fun u : Fin d → ℝ ↦ u k) = U₁ :=
    (measurePreserving_eval (fun _ : Fin d ↦ U₁) k).map_eq
  have hmap_prod : (μ.prod Ud).map proj = μ.prod U₁ := by
    have hprod_map := (Measure.map_prod_map μ Ud measurable_id (measurable_pi_apply k)).symm
    rwa [Measure.map_id, hproj] at hprod_map
  let f : (Fin d → ℝ) × ℝ → ℝ :=
    fun q ↦ q.2 * marginalCdf μ k (q.1 k) + (1 - q.2) * marginalCdfLeft μ k (q.1 k)
  have hf_meas : Measurable f := by
    have hx : Measurable fun q : (Fin d → ℝ) × ℝ ↦ q.1 k :=
      (measurable_pi_apply k).comp measurable_fst
    exact (measurable_snd.mul ((monotone_marginalCdf μ k).measurable.comp hx)).add
      ((measurable_const.sub measurable_snd).mul
        ((monotone_marginalCdfLeft μ k).measurable.comp hx))
  have hpre : (μ.prod Ud).real
      {p : (Fin d → ℝ) × (Fin d → ℝ) | randomizedIntegralTransform μ p.1 p.2 k ≤ w} =
      (μ.prod U₁).real (f ⁻¹' Set.Iic w) := by
    have hset1 : {p : (Fin d → ℝ) × (Fin d → ℝ) | randomizedIntegralTransform μ p.1 p.2 k ≤ w} =
        proj ⁻¹' (f ⁻¹' Set.Iic w) := rfl
    rw [← hmap_prod, measureReal_def, hset1,
      ← Measure.map_apply hproj_meas (hf_meas measurableSet_Iic), ← measureReal_def]
  rw [hpre]
  let μk : Measure ℝ := μ.map fun z : Fin d → ℝ ↦ z k
  have hμk : IsProbabilityMeasure μk :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr ‹_›
  let q : ℝ := μk.quantile w
  let F0 : ℝ := marginalCdfLeft μ k q
  let F1 : ℝ := marginalCdf μ k q
  have hF0_le_w : F0 ≤ w := by
    dsimp [F0]; rw [marginalCdfLeft_eq_measureReal_Iio_map]
    exact Measure.measureReal_Iio_quantile_le μk hw0
  have hw_le_F1 : w ≤ F1 := by
    dsimp [F1]; rw [marginalCdf_eq_cdf_map]; exact Measure.le_cdf_quantile μk hw1
  let c : ℝ := if F0 = F1 then 1 else (w - F0) / (F1 - F0)
  let h : (Fin d → ℝ) → ℝ := fun x ↦ if x k < q then 1 else if x k = q then c else 0
  have hae_plateau : ∀ᵐ x ∂μ, ¬ (q < x k ∧ ProbabilityTheory.cdf μk q =
      ProbabilityTheory.cdf μk (x k)) := by
    have hp := Measure.ae_not_of_lt_of_cdf_eq μk q
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable
      (MeasurableSet.compl (measurableSet_lt measurable_const measurable_id |>.inter
        (measurableSet_eq_fun measurable_const
          (ProbabilityTheory.monotone_cdf μk).measurable)))).mp hp
  have hslice_ae : ∀ᵐ x ∂μ,
      U₁ (Prod.mk x ⁻¹' (f ⁻¹' Set.Iic w)) = ENNReal.ofReal (h x) := by
    filter_upwards [hae_plateau] with x hx_plat
    rw [← ENNReal.ofReal_toReal (measure_ne_top U₁ _)]
    congr 1
    change U₁.real {u : ℝ | f (x, u) ≤ w} = h x
    dsimp [h]
    split_ifs with hlt heq
    · have hFx_lt : marginalCdf μ k (x k) < w := by
        rw [marginalCdf_eq_cdf_map]; exact (Measure.lt_quantile_iff μk hw0 hw1).mp hlt
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ {u : ℝ | f (x, u) ≤ w} := by
        rintro u ⟨hu0, hu1⟩; dsimp [f]
        have hle := marginalCdfLeft_le_marginalCdf μ k (x k)
        calc u * marginalCdf μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k)
            ≤ u * marginalCdf μ k (x k) + (1 - u) * marginalCdf μ k (x k) := by gcongr
          _ = marginalCdf μ k (x k) := by ring
          _ ≤ w := hFx_lt.le
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
        Set.inter_eq_right.mpr hsub, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    · have hFx_eq1 : marginalCdf μ k (x k) = F1 := congrArg (marginalCdf μ k) heq
      have hFx_eq0 : marginalCdfLeft μ k (x k) = F0 := congrArg (marginalCdfLeft μ k) heq
      dsimp [c]
      split_ifs with hF01
      · have hF0w : F0 = w := le_antisymm hF0_le_w (hF01 ▸ hw_le_F1)
        have hF1w : F1 = w := hF01.symm.trans hF0w
        have hsub : Set.Icc (0 : ℝ) 1 ⊆ {u : ℝ | f (x, u) ≤ w} := fun u _ ↦ by
          change u * marginalCdf μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k) ≤ w
          rw [hFx_eq1, hFx_eq0, hF0w, hF1w]; linarith
        rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
          Set.inter_eq_right.mpr hsub, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
      · have hpos : 0 < F1 - F0 := sub_pos.mpr (lt_of_le_of_ne (hF0_le_w.trans hw_le_F1) hF01)
        let α : ℝ := (w - F0) / (F1 - F0)
        have hset : {u : ℝ | f (x, u) ≤ w} = Set.Iic α := by
          ext u
          change u * marginalCdf μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k) ≤ w ↔ u ≤ α
          rw [hFx_eq1, hFx_eq0, le_div_iff₀ hpos]
          have hlin : u * F1 + (1 - u) * F0 - F0 = u * (F1 - F0) := by ring
          rw [← hlin, sub_le_sub_iff_right]
        rw [hset]
        exact volume_real_Icc_inter_Iic (div_nonneg (sub_nonneg.mpr hF0_le_w) hpos.le)
          ((div_le_one hpos).mpr (sub_le_sub_right hw_le_F1 F0))
    · have hgt : q < x k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hw_le_left : w ≤ marginalCdfLeft μ k (x k) := by
        refine hw_le_F1.trans ?_; dsimp [F1]
        rw [marginalCdf_eq_cdf_map, marginalCdfLeft_eq_measureReal_Iio_map,
          ProbabilityTheory.cdf_eq_real]
        exact measureReal_mono (Set.Iic_subset_Iio.mpr hgt)
      rcases lt_or_eq_of_le hw_le_left with hw_lt | hw_eq
      · have hdisj : {u : ℝ | f (x, u) ≤ w} ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro hle hu0 hu1; dsimp [f] at hle
          have hmono := marginalCdfLeft_le_marginalCdf μ k (x k)
          have hge : marginalCdfLeft μ k (x k) ≤
              u * marginalCdf μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k) := by
            calc marginalCdfLeft μ k (x k)
                = u * marginalCdfLeft μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k) := by ring
              _ ≤ u * marginalCdf μ k (x k) + (1 - u) * marginalCdfLeft μ k (x k) := by gcongr
          linarith
        rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, hdisj, measure_empty,
          ENNReal.toReal_zero]
      · have hstrict_jump : marginalCdfLeft μ k (x k) < marginalCdf μ k (x k) := by
          refine lt_of_le_of_ne (marginalCdfLeft_le_marginalCdf μ k (x k)) fun heq_jump ↦ ?_
          apply hx_plat; refine ⟨hgt, ?_⟩
          rw [← marginalCdf_eq_cdf_map, ← marginalCdf_eq_cdf_map]
          have : F1 = marginalCdfLeft μ k (x k) := le_antisymm (by
            dsimp [F1]; rw [marginalCdf_eq_cdf_map, marginalCdfLeft_eq_measureReal_Iio_map,
              ProbabilityTheory.cdf_eq_real]
            exact measureReal_mono (Set.Iic_subset_Iio.mpr hgt)) (hw_eq ▸ hw_le_F1)
          exact this.trans heq_jump
        have hsub : {u : ℝ | f (x, u) ≤ w} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} := by
          rintro u ⟨hle, hu0, _⟩; rw [Set.mem_singleton_iff]; dsimp [f] at hle
          have hpos : 0 < marginalCdf μ k (x k) - marginalCdfLeft μ k (x k) :=
            sub_pos.mpr hstrict_jump
          have hprod : u * (marginalCdf μ k (x k) - marginalCdfLeft μ k (x k)) ≤ 0 := by linarith
          exact le_antisymm (nonpos_of_mul_nonpos_left hprod hpos) hu0
        rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
          measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero]
  have hh_meas : Measurable h := by
    have hk : Measurable fun x : Fin d → ℝ ↦ x k := measurable_pi_apply k
    exact Measurable.ite (measurableSet_lt hk measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const measurable_const)
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ by
    dsimp [h, c]; split_ifs with hlt heq hF01
    · exact zero_le_one
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.mpr hF0_le_w) (sub_nonneg.mpr (hF0_le_w.trans hw_le_F1))
    · exact le_rfl
  have hh_le_one : ∀ x, h x ≤ 1 := fun x ↦ by
    dsimp [h, c]; split_ifs with hlt heq hF01
    · exact le_rfl
    · exact le_rfl
    · have hpos : 0 < F1 - F0 := sub_pos.mpr (lt_of_le_of_ne (hF0_le_w.trans hw_le_F1) hF01)
      exact (div_le_one hpos).mpr (sub_le_sub_right hw_le_F1 F0)
    · exact zero_le_one
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hh_nonneg x)]; exact hh_le_one x)
  rw [measureReal_def, Measure.prod_apply (hf_meas measurableSet_Iic),
    lintegral_congr_ae hslice_ae,
    ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hh_nonneg)]
  have hh_eq_ind : h = {x : Fin d → ℝ | x k < q}.indicator (fun _ ↦ (1 : ℝ)) +
      {x : Fin d → ℝ | x k = q}.indicator (fun _ ↦ c) := by
    ext x; simp only [h, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hlt heq
    · exact absurd heq (ne_of_lt hlt)
    · simp
    · simp
    · simp
  have hs1 : MeasurableSet {x : Fin d → ℝ | x k < q} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  have hs2 : MeasurableSet {x : Fin d → ℝ | x k = q} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  rw [hh_eq_ind]
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hs1)
    ((integrable_const c).indicator hs2), integral_indicator_const (1 : ℝ) hs1,
    integral_indicator_const c hs2, smul_eq_mul, mul_one]
  have hμ_lt : μ.real {x : Fin d → ℝ | x k < q} = F0 := rfl
  have hμ_eq : μ.real {x : Fin d → ℝ | x k = q} = F1 - F0 := by
    have hdiff : {x : Fin d → ℝ | x k = q} =
        {x : Fin d → ℝ | x k ≤ q} \ {x : Fin d → ℝ | x k < q} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, le_iff_lt_or_eq]
      exact ⟨fun hxq ↦ ⟨Or.inr hxq, not_lt_of_ge hxq.symm.le⟩,
        fun ⟨h, hnlt⟩ ↦ h.elim (fun hlt ↦ absurd hlt hnlt) id⟩
    have hsub : {x : Fin d → ℝ | x k < q} ⊆ {x : Fin d → ℝ | x k ≤ q} :=
      fun _ (hx : _ < q) ↦ le_of_lt hx
    rw [hdiff, measureReal_sdiff hsub hs1]; rfl
  rw [hμ_lt, smul_eq_mul, hμ_eq]; dsimp [c]
  split_ifs with hF01
  · rw [hF01] at hF0_le_w ⊢
    rw [sub_self, zero_mul, add_zero]
    exact le_antisymm hF0_le_w hw_le_F1
  · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hF01))]; ring

private lemma randomizedIntegralTransform_bounds {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] {x u : Fin d → ℝ} {k : Fin d} (hu0 : 0 ≤ u k) (hu1 : u k ≤ 1) :
    marginalCdfLeft μ k (x k) ≤ randomizedIntegralTransform μ x u k ∧
      randomizedIntegralTransform μ x u k ≤ marginalCdf μ k (x k) := by
  have hle := marginalCdfLeft_le_marginalCdf μ k (x k)
  simp only [randomizedIntegralTransform_apply]
  refine ⟨?_, ?_⟩
  · calc marginalCdfLeft μ k (x k)
        = u k * marginalCdfLeft μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k) := by ring
      _ ≤ u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k) := by gcongr
  · calc u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdfLeft μ k (x k)
        ≤ u k * marginalCdf μ k (x k) + (1 - u k) * marginalCdf μ k (x k) := by gcongr
      _ = marginalCdf μ k (x k) := by ring

private lemma ae_snd_mem_unitCube {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    ∀ᵐ p : (Fin d → ℝ) × (Fin d → ℝ)
      ∂(μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))),
      p.2 ∈ unitCube d := by
  let U₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU₁ : IsProbabilityMeasure U₁ := ⟨by simp [U₁]⟩
  let Ud : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ U₁
  have hUd_cube : Ud (unitCube d)ᶜ = 0 := by
    have hcompl : (unitCube d)ᶜ = ⋃ k : Fin d, {u : Fin d → ℝ | u k ∉ Set.Icc (0 : ℝ) 1} := by
      ext u; simp [mem_unitCube_iff]
    rw [hcompl, measure_iUnion_null_iff]
    intro k
    have hpre : {u : Fin d → ℝ | u k ∉ Set.Icc (0 : ℝ) 1} =
        (fun u : Fin d → ℝ ↦ u k) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl,
      (measurePreserving_eval (fun _ : Fin d ↦ U₁) k).map_eq]
    simp [U₁]
  have hprod : (μ.prod Ud) (Set.univ ×ˢ (unitCube d)ᶜ) = 0 := by
    rw [Measure.prod_prod, hUd_cube, mul_zero]
  have hset : {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ p.2 ∈ unitCube d} =
      Set.univ ×ˢ (unitCube d)ᶜ := by ext p; simp
  rw [ae_iff, hset]
  exact hprod

private lemma volume_restrict_Icc_Iic (w : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic w) =
      if w < 0 then 0 else if 1 ≤ w then 1 else ENNReal.ofReal w := by
  rw [Measure.restrict_apply measurableSet_Iic]
  split_ifs with hw0 hw1
  · have hemp : Set.Iic w ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨huw, hu0, _⟩; linarith
    rw [hemp, measure_empty]
  · have huniv : Set.Iic w ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
      rintro ⟨_, hu1⟩; exact hu1.trans hw1
    rw [huniv, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  · have hinter : Set.Iic w ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 w := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans (le_of_not_ge hw1)⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero]

/-- For **any** Borel probability measure `μ` on `Fin d → ℝ`, each coordinate of the randomized
integral transform pushes `μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc 0 1))`
forward to `volume.restrict (Set.Icc 0 1)`. -/
theorem map_randomizedIntegralTransform_coord_eq_volume_restrict {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (k : Fin d) :
    (μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).map
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 k) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let P := μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
  let T : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦ randomizedIntegralTransform μ p.1 p.2 k
  have hT : Measurable T := measurable_randomizedIntegralTransform_coord μ k
  have hU₁ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hP_prob : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod _))
  have hP_map : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hP_prob
  have hae_unit : ∀ᵐ p ∂P, T p ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_snd_mem_unitCube μ] with p hp
    exact mem_unitCube_iff.mp (randomizedIntegralTransform_mem_unitCube hp) k
  refine Measure.ext_of_Iic (P.map T) (volume.restrict (Set.Icc (0 : ℝ) 1)) fun w ↦ ?_
  rw [Measure.map_apply hT measurableSet_Iic, volume_restrict_Icc_Iic]
  split_ifs with hw0 hw1
  · exact measure_eq_zero_iff_ae_notMem.mpr
      (hae_unit.mono fun p hp hle ↦ not_lt_of_ge (hp.1.trans hle) hw0)
  · have huniv : P (T ⁻¹' Set.Iic w) = P Set.univ :=
      (ae_mem_iff_measure_eq (hT measurableSet_Iic).nullMeasurableSet).mp
        (hae_unit.mono fun p hp ↦ hp.2.trans hw1)
    rw [huniv, measure_univ]
  rcases eq_or_lt_of_le (not_lt.mp hw0) with rfl | hw_pos
  · rw [ENNReal.ofReal_zero]
    let E : ℕ → Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      fun n ↦ T ⁻¹' Set.Iic (1 / ((n + 1 : ℕ) + 1 : ℝ))
    have hE_anti : Antitone E := fun m n hmn p hp ↦ by
      simp only [E, Set.mem_preimage, Set.mem_Iic] at hp ⊢
      refine hp.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)
      linarith
    have hE_inter : (⋂ n : ℕ, E n) = T ⁻¹' Set.Iic (0 : ℝ) := by
      ext p; simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hp n ↦ hp.trans (by positivity)⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ hn_pos]; have h1lt : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
        push_cast; nlinarith
      simpa using (h n).trans h1
    have htend := tendsto_measure_iInter_atTop (fun n ↦ (hT measurableSet_Iic).nullMeasurableSet)
      hE_anti ⟨0, measure_ne_top P _⟩
    rw [hE_inter] at htend
    have hlim : Filter.Tendsto (fun n : ℕ ↦ P (E n)) Filter.atTop (𝓝 0) := by
      have hseq : ∀ n : ℕ, P (E n) = ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
        intro n
        have hpos : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        have hlt1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hreal := map_randomizedIntegralTransform_coord_Iic_of_Ioo μ k hpos hlt1
        rw [measureReal_def] at hreal
        have hP_eq : P (E n) = (μ.prod (Measure.pi fun _ : Fin d ↦
            volume.restrict (Set.Icc (0 : ℝ) 1)))
            {p : (Fin d → ℝ) × (Fin d → ℝ) |
              randomizedIntegralTransform μ p.1 p.2 k ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1)} := rfl
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hP_eq, hreal]
      simp_rw [hseq]
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
    exact tendsto_nhds_unique htend hlim
  · have hreal := map_randomizedIntegralTransform_coord_Iic_of_Ioo μ k hw_pos (not_le.mp hw1)
    rw [measureReal_def] at hreal
    have hP_eq : P (T ⁻¹' Set.Iic w) = (μ.prod (Measure.pi fun _ : Fin d ↦
        volume.restrict (Set.Icc (0 : ℝ) 1)))
        {p : (Fin d → ℝ) × (Fin d → ℝ) | randomizedIntegralTransform μ p.1 p.2 k ≤ w} := rfl
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hP_eq, hreal]

/-- **Lemma 4 (`\label{lem:uniformization}`, Uniformization under strictly increasing
marginal CDFs)**: if `μ` is a Borel probability measure on `Fin d → ℝ` supported on `unitCube d`
whose marginal CDFs are strictly increasing on `[0, 1]`, then under
`μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc 0 1))`:
1. Every coordinate `k : Fin d` of `randomizedIntegralTransform μ` pushes forward to
   `volume.restrict (Set.Icc 0 1)`, and
2. For all `x, u ∈ unitCube d` and all `t : Fin d → ℝ` with `∀ k, 0 ≤ t k`,
   `x ∈ anchoredBox t ↔
     randomizedIntegralTransform μ x u ∈ anchoredBox (fun k ↦ marginalCdf μ k (t k))`. -/
theorem uniformization_of_strictMono {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (_hsupp : μ (unitCube d)ᶜ = 0)
    (hmono : ∀ k : Fin d, StrictMonoOn (marginalCdf μ k) (Set.Icc (0 : ℝ) 1)) :
    (∀ k : Fin d,
      (μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 k) =
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ x ∈ unitCube d, ∀ u ∈ unitCube d, ∀ t : Fin d → ℝ, (∀ k : Fin d, 0 ≤ t k) →
      (x ∈ anchoredBox t ↔
        randomizedIntegralTransform μ x u ∈ anchoredBox (fun k ↦ marginalCdf μ k (t k)))) := by
  refine ⟨fun k ↦ map_randomizedIntegralTransform_coord_eq_volume_restrict μ k, ?_⟩
  intro x hx u hu t ht
  rw [mem_unitCube_iff] at hx hu
  simp only [mem_anchoredBox_iff]
  refine ⟨fun hxt k ↦ ?_, fun hyt k ↦ ⟨(hx k).1, ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ := randomizedIntegralTransform_bounds μ (hu k).1 (hu k).2 (x := x) (k := k)
    exact ⟨(marginalCdfLeft_nonneg μ k (x k)).trans hlo,
      hhi.trans (monotone_marginalCdf μ k (hxt k).2)⟩
  · by_contra htx; push Not at htx
    obtain ⟨z, htz, hzx⟩ := exists_between htx
    have hstrict := hmono k ⟨ht k, htx.le.trans (hx k).2⟩
      ⟨(ht k).trans htz.le, hzx.le.trans (hx k).2⟩ htz
    have hle_left : marginalCdf μ k z ≤ marginalCdfLeft μ k (x k) :=
      measureReal_mono (fun _ hw ↦ lt_of_le_of_lt hw hzx)
    obtain ⟨hlo, _⟩ := randomizedIntegralTransform_bounds μ (hu k).1 (hu k).2 (x := x) (k := k)
    exact not_lt_of_ge (hyt k).2 (hstrict.trans_le (hle_left.trans hlo))

/-- **Unconditional almost-everywhere uniformization**: for **any** Borel probability measure `μ`
on `Fin d → ℝ` supported on `unitCube d` (with no strict monotonicity assumption), under
`μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc 0 1))`:
1. Every coordinate `k : Fin d` of `randomizedIntegralTransform μ` pushes forward to
   `volume.restrict (Set.Icc 0 1)`, and
2. Almost surely in `(x, u)`, simultaneously for all `t : Fin d → ℝ`,
   `x ∈ anchoredBox t ↔
     randomizedIntegralTransform μ x u ∈ anchoredBox (fun k ↦ marginalCdf μ k (t k))`. -/
theorem uniformization_general_ae_anchoredBox_iff {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : μ (unitCube d)ᶜ = 0) :
    (∀ k : Fin d,
      (μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 k) =
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ᵐ p : (Fin d → ℝ) × (Fin d → ℝ)
      ∂(μ.prod (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))),
      ∀ t : Fin d → ℝ,
        p.1 ∈ anchoredBox t ↔
          randomizedIntegralTransform μ p.1 p.2 ∈ anchoredBox (fun k ↦ marginalCdf μ k (t k))) := by
  refine ⟨fun k ↦ map_randomizedIntegralTransform_coord_eq_volume_restrict μ k, ?_⟩
  let U₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU₁ : IsProbabilityMeasure U₁ := ⟨by simp [U₁]⟩
  let Ud : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ U₁
  let P : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := μ.prod Ud
  have hae_x_cube : ∀ᵐ p ∂P, p.1 ∈ unitCube d := by
    rw [ae_iff]
    have hsub : {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ p.1 ∈ unitCube d} =
        (unitCube d)ᶜ ×ˢ Set.univ := by ext p; simp
    rw [hsub]; dsimp [P]; rw [Measure.prod_prod, hsupp, zero_mul]
  have hae_u_ioo : ∀ᵐ p ∂P, ∀ k : Fin d, p.2 k ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro k
    have hpre : {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ p.2 k ∈ Set.Ioo (0 : ℝ) 1} =
        Set.univ ×ˢ ((fun u : Fin d → ℝ ↦ u k) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_preimage,
        Set.mem_compl_iff, true_and]
    rw [ae_iff, hpre]
    have hnull : Ud ((fun u : Fin d → ℝ ↦ u k) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Ioo.compl,
        (measurePreserving_eval (fun _ : Fin d ↦ U₁) k).map_eq,
        Measure.restrict_apply measurableSet_Ioo.compl]
      have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ), (1 : ℝ)} := by
        rintro y ⟨hy_not, hy0, hy1⟩
        simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hy_not
        rcases hy_not with hy_le | hy_ge
        · exact Or.inl (le_antisymm hy_le hy0)
        · exact Or.inr (le_antisymm hy1 hy_ge)
      exact measure_mono_null hsub ((Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume)
    dsimp [P]; rw [Measure.prod_prod]
    have hnull' : Ud (((fun u : Fin d → ℝ ↦ u k) ⁻¹' Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := hnull
    rw [hnull', mul_zero]
  have hae_no_plateau : ∀ᵐ p ∂P, ∀ k : Fin d, ∀ q : ℚ,
      ¬ ((q : ℝ) < p.1 k ∧ marginalCdf μ k (q : ℝ) = marginalCdf μ k (p.1 k)) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro q
    let μk : Measure ℝ := μ.map fun z : Fin d → ℝ ↦ z k
    have hμk : IsProbabilityMeasure μk :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr ‹_›
    have hp := Measure.ae_not_of_lt_of_cdf_eq μk (q : ℝ)
    have hmeas_set : MeasurableSet
        {y : ℝ | (q : ℝ) < y ∧ ProbabilityTheory.cdf μk (q : ℝ) = ProbabilityTheory.cdf μk y} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_eq_fun measurable_const (ProbabilityTheory.monotone_cdf μk).measurable)
    have hμ_null : μ {x : Fin d → ℝ | (q : ℝ) < x k ∧
        marginalCdf μ k (q : ℝ) = marginalCdf μ k (x k)} = 0 := by
      have heq :
          {x : Fin d → ℝ | (q : ℝ) < x k ∧ marginalCdf μ k (q : ℝ) = marginalCdf μ k (x k)} =
          (fun z : Fin d → ℝ ↦ z k) ⁻¹'
            {y : ℝ | (q : ℝ) < y ∧
              ProbabilityTheory.cdf μk (q : ℝ) = ProbabilityTheory.cdf μk y} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, marginalCdf_eq_cdf_map]; rfl
      rw [heq, ← Measure.map_apply (measurable_pi_apply k) hmeas_set]
      simpa [ae_iff] using hp
    rw [ae_iff]
    have hsub : {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ ¬ ((q : ℝ) < p.1 k ∧
        marginalCdf μ k (q : ℝ) = marginalCdf μ k (p.1 k))} =
        {x : Fin d → ℝ | (q : ℝ) < x k ∧
          marginalCdf μ k (q : ℝ) = marginalCdf μ k (x k)} ×ˢ Set.univ := by ext p; simp
    rw [hsub]; dsimp [P]; rw [Measure.prod_prod, hμ_null, zero_mul]
  filter_upwards [hae_x_cube, hae_u_ioo, hae_no_plateau] with p hx_cube hu_ioo hno_plat t
  rw [mem_unitCube_iff] at hx_cube
  simp only [mem_anchoredBox_iff]
  refine ⟨fun hxt k ↦ ?_, fun hyt k ↦ ⟨(hx_cube k).1, ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ :=
      randomizedIntegralTransform_bounds μ (hu_ioo k).1.le (hu_ioo k).2.le (x := p.1) (k := k)
    exact ⟨(marginalCdfLeft_nonneg μ k (p.1 k)).trans hlo,
      hhi.trans (monotone_marginalCdf μ k (hxt k).2)⟩
  · by_contra htx; push Not at htx
    obtain ⟨q, htq, hqx⟩ := exists_rat_btwn htx
    have hq_le_left : marginalCdf μ k (q : ℝ) ≤ marginalCdfLeft μ k (p.1 k) :=
      measureReal_mono (fun _ hw ↦ lt_of_le_of_lt hw hqx)
    have ht_le_q : marginalCdf μ k (t k) ≤ marginalCdf μ k (q : ℝ) :=
      monotone_marginalCdf μ k htq.le
    obtain ⟨hleft_le_y, _⟩ :=
      randomizedIntegralTransform_bounds μ (hu_ioo k).1.le (hu_ioo k).2.le (x := p.1) (k := k)
    have heq_left : marginalCdfLeft μ k (p.1 k) = randomizedIntegralTransform μ p.1 p.2 k :=
      le_antisymm hleft_le_y ((hyt k).2.trans (ht_le_q.trans hq_le_left))
    have hprod_zero : p.2 k * (marginalCdf μ k (p.1 k) - marginalCdfLeft μ k (p.1 k)) = 0 := by
      simp only [randomizedIntegralTransform_apply] at heq_left; linarith
    have hjump_zero : marginalCdf μ k (p.1 k) = marginalCdfLeft μ k (p.1 k) := by
      rcases mul_eq_zero.mp hprod_zero with hu_z | hdiff_z
      · exact absurd hu_z (ne_of_gt (hu_ioo k).1)
      · exact sub_eq_zero.mp hdiff_z
    have hq_eq : marginalCdf μ k (q : ℝ) = marginalCdf μ k (p.1 k) :=
      le_antisymm (hq_le_left.trans (marginalCdfLeft_le_marginalCdf μ k (p.1 k))) (by
        rw [hjump_zero, heq_left]; exact (hyt k).2.trans ht_le_q)
    exact hno_plat k q ⟨hqx, hq_eq⟩

end Uniformization

example :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    (∀ k : Fin 2,
      (μ.prod (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2 k) =
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ᵐ p : (Fin 2 → ℝ) × (Fin 2 → ℝ)
      ∂(μ.prod (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))),
      ∀ t : Fin 2 → ℝ,
        p.1 ∈ anchoredBox t ↔
          randomizedIntegralTransform μ p.1 p.2 ∈
            anchoredBox (fun k ↦ marginalCdf μ k (t k))) := by
  let U₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU₁ : IsProbabilityMeasure U₁ := ⟨by simp [U₁]⟩
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ U₁
  have hsupp : μ (unitCube 2)ᶜ = 0 := by
    have hcompl : (unitCube 2)ᶜ = ⋃ k : Fin 2, {u : Fin 2 → ℝ | u k ∉ Set.Icc (0 : ℝ) 1} := by
      ext u
      simp only [Set.mem_compl_iff, mem_unitCube_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.mem_Icc, not_forall]
    rw [hcompl, measure_iUnion_null_iff]
    intro k
    have hpre : {u : Fin 2 → ℝ | u k ∉ Set.Icc (0 : ℝ) 1} =
        (fun u : Fin 2 → ℝ ↦ u k) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl,
      (measurePreserving_eval (fun _ : Fin 2 ↦ U₁) k).map_eq]
    simp [U₁]
  exact uniformization_general_ae_anchoredBox_iff (d := 2) hsupp

end Papers.arxiv_2607_12263
