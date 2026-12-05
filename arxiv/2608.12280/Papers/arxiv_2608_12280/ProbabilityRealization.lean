module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Control.MeanFieldControl.RichSampling
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Probability Realization and Unit-Ball Sequence Moment Spaces

This module formalizes the probabilistic realization and weak-compactness infrastructure for
the countable extension step in Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu,
*Grothendieck's theorem for Bessel sequences* (`arXiv:2608.12280v1`, Section 2):

1. **Realization of Borel Probability Measures on Compact Metric Spaces**:
   Every Borel probability measure $\nu$ on a nonempty compact metric space $X$ is the
   pushforward of Lebesgue measure on $[0, 1]$ along a Borel measurable map
   (`exists_measurable_map_Icc_eq_of_compactSpace`,
   `exists_measurable_Icc_preimage_eq_of_compactSpace`,
   `exists_measurable_unitInterval_map_eq`,
   `exists_measurable_unitInterval_preimage_eq`, and
   `exists_measurable_map_Icc_eq_probabilityMeasure`).
2. **Product Metric and Moment Sets on Unit-Ball Sequence Spaces**:
   The explicit compatible metric
   $d(y, z) = \sum_{n=0}^{\infty} 2^{-(n+1)} \min(1, \|y_n - z_n\|)$ on
   $\mathbb{D}^{\mathbb{N}}$ (`unitDiskSeqDist`, `unitDiskSeqMetricSpace`,
   `isOpen_iff_unitDiskSeqDist`, `tendsto_iff_unitDiskSeqDist_tendsto_zero`,
   `tendsto_unitDiskSeqDist_zero_iff_forall_tendsto`) and the closed, compact second-moment sets
   $\mathcal{C}_{jk}$ of Borel probability measures on
   $Z_{\mathbb{K}} = \{z \in \mathbb{K} : \|z\| \le 1\}^{\mathbb{N}}$ over any `[RCLike 𝕜]`
   (`unitBallMomentSet`, `isClosed_unitBallMomentSet`, `isCompact_unitBallMomentSet`,
   `isCompact_biInter_unitBallMomentSet`).
3. **Zero-Extension Pushforwards and $L^\infty([0, 1])$ Realization**:
   The continuous zero-extension map $\iota_F$ from finite coordinate sets $F \subseteq \mathbb{N}$
   into $Z_{\mathbb{K}}$ (`extendUnitBallFinset`, `continuous_extendUnitBallFinset`), construction
   of finite-dimensional law pushforwards $\nu_F \in \bigcap_{j, k \in F} \mathcal{C}_{jk}$ from
   $L^\infty([0, 1])$ correlations (`exists_mem_unitBallMomentSet_of_finset_lp`), and extraction of
   uniformly bounded Borel measurable and $L^\infty([0, 1])$ functions on $[0, 1]$ realizing all
   pairwise moments of any $\nu \in \mathcal{P}(Z_{\mathbb{K}})$
   (`exists_bounded_measurable_of_probabilityMeasure`, `exists_lp_top_of_probabilityMeasure`).

## Main declarations (`Papers.arxiv_2608_12280.MeasureTheory`)

- `exists_measurable_map_Icc_eq_of_compactSpace`,
  `exists_measurable_Icc_preimage_eq_of_compactSpace`, `exists_measurable_unitInterval_map_eq`,
  `exists_measurable_unitInterval_preimage_eq`, `exists_measurable_map_Icc_eq_probabilityMeasure`:
  Borel measurable realization of probability measures on nonempty compact metric and metrizable
  spaces over $[0, 1]$.
- `unitDiskSeqDist`, `summable_unitDiskSeqDist_term`, `unitDiskSeqDist_nonneg`,
  `unitDiskSeqDist_le_one`, `unitDiskSeqDist_comm`, `unitDiskSeqDist_triangle`,
  `min_norm_sub_le_unitDiskSeqDist`, `unitDiskSeqDist_eq_zero_iff`, `continuous_unitDiskSeqDist`,
  `isOpen_iff_unitDiskSeqDist`, `unitDiskSeqMetricSpace`,
  `unitDiskSeqMetricSpace_toTopologicalSpace`, `tendsto_iff_unitDiskSeqDist_tendsto_zero`,
  `tendsto_unitDiskSeqDist_zero_iff_forall_tendsto`: explicit compatible metric on
  $\mathbb{D}^{\mathbb{N}}$ and equivalence with the product topology and coordinatewise
  convergence.
- `unitBallMomentSet`, `mem_unitBallMomentSet_iff`, `integrable_coord_mul_star`,
  `continuous_integral_coord_mul_star`, `isClosed_unitBallMomentSet`, `isCompact_unitBallMomentSet`,
  `isClosed_biInter_unitBallMomentSet`, `isCompact_biInter_unitBallMomentSet`,
  `dirac_mem_unitBallMomentSet_iff`, `norm_le_one_of_mem_unitBallMomentSet`,
  `unitBallMomentSet_eq_empty_of_one_lt_norm`, `mem_unitBallMomentSet_symm_iff`: moment sets
  $\mathcal{C}_{jk}$ in $\mathcal{P}(Z_{\mathbb{K}})$, weak closedness/compactness, and moment
  norm bounds.
- `extendUnitBallFinset`, `continuous_extendUnitBallFinset`, `measurable_extendUnitBallFinset`,
  `integral_coord_mul_star_map_extendUnitBallFinset`,
  `integral_coord_mul_star_map_extendUnitBallFinset_of_notMem`,
  `exists_mem_unitBallMomentSet_of_finset_lp`, `exists_bounded_measurable_of_probabilityMeasure`,
  `exists_lp_top_of_probabilityMeasure`: finite-coordinate zero-extension $\iota_F$,
  finite-marginals moment realization $\nu_F$, and $L^\infty([0, 1])$ realization of any
  $\nu \in \mathcal{P}(Z_{\mathbb{K}})$.

## Source correspondence

- `\label{lem:probability_realization}`: `exists_measurable_unitInterval_preimage_eq`,
  `exists_measurable_unitInterval_map_eq`, `exists_measurable_map_Icc_eq_of_compactSpace`,
  `exists_measurable_Icc_preimage_eq_of_compactSpace`,
  `exists_measurable_map_Icc_eq_probabilityMeasure`.
- `\label{thm:countable_gram_realization}` (probabilistic compactness and realization framework):
  `unitDiskSeqDist`, `unitDiskSeqMetricSpace`, `isOpen_iff_unitDiskSeqDist`,
  `tendsto_iff_unitDiskSeqDist_tendsto_zero`, `unitBallMomentSet`, `isClosed_unitBallMomentSet`,
  `isCompact_unitBallMomentSet`, `extendUnitBallFinset`, `continuous_extendUnitBallFinset`,
  `exists_mem_unitBallMomentSet_of_finset_lp`, `exists_bounded_measurable_of_probabilityMeasure`,
  `exists_lp_top_of_probabilityMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_12280

open _root_.MeasureTheory

namespace MeasureTheory

/-! ### Realization of Borel probability measures on compact metric spaces -/

section ProbabilityRealization

/-- Every Borel probability measure $\nu$ on a nonempty compact metric space $X$ is the pushforward
of Lebesgue measure restricted to $[0, 1]$ along a Borel measurable map $T : \mathbb{R} \to X$. -/
theorem exists_measurable_map_Icc_eq_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ T : ℝ → X, Measurable T ∧ (volume.restrict (Set.Icc (0 : ℝ) 1)).map T = ν :=
  PaperLib.ProbabilityTheory.exists_measurable_map_volume_Icc_eq ν

/-- Preimage formulation on $\mathbb{R}$ of probability realization: for every Borel probability
measure $\nu$ on a nonempty compact metric space $X$, there exists a Borel measurable map
$T_0 : \mathbb{R} \to X$ such that $\lambda([0, 1] \cap T_0^{-1}(B)) = \nu(B)$ for every Borel set
$B \subseteq X$. -/
theorem exists_measurable_Icc_preimage_eq_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ T₀ : ℝ → X, Measurable T₀ ∧
      ∀ ⦃B : Set X⦄, MeasurableSet B → volume (Set.Icc (0 : ℝ) 1 ∩ T₀ ⁻¹' B) = ν B := by
  obtain ⟨T₀, hT₀_meas, hT₀_map⟩ := exists_measurable_map_Icc_eq_of_compactSpace ν
  refine ⟨T₀, hT₀_meas, fun B hB ↦ ?_⟩
  rw [← hT₀_map, Measure.map_apply hT₀_meas hB, Measure.restrict_apply (hT₀_meas hB),
    Set.inter_comm]

/-- Pushforward formulation on the subtype $[0, 1]$: every Borel probability measure $\nu$ on a
nonempty compact metric space $X$ is the pushforward of Lebesgue measure on $[0, 1]$ along a Borel
measurable map $T : [0, 1] \to X$. -/
theorem exists_measurable_unitInterval_map_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ T : Set.Icc (0 : ℝ) 1 → X,
      Measurable T ∧ (volume : Measure (Set.Icc (0 : ℝ) 1)).map T = ν := by
  obtain ⟨T₀, hT₀_meas, hT₀_map⟩ := exists_measurable_map_Icc_eq_of_compactSpace ν
  refine ⟨fun t ↦ T₀ t.1, hT₀_meas.comp measurable_subtype_coe, ?_⟩
  have hcoe : (volume : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val =
      volume.restrict (Set.Icc (0 : ℝ) 1) :=
    unitInterval.measurePreserving_coe.map_eq
  change (volume : Measure (Set.Icc (0 : ℝ) 1)).map (T₀ ∘ Subtype.val) = ν
  rw [← Measure.map_map hT₀_meas measurable_subtype_coe, hcoe, hT₀_map]

/-- **Realization of a probability measure**: for every Borel probability measure $\nu$ on a
nonempty compact metric space $X$, there exists a Borel measurable map $T : [0, 1] \to X$ such
that $\lambda(T^{-1}(B)) = \nu(B)$ for every Borel set $B \subseteq X$. -/
theorem exists_measurable_unitInterval_preimage_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ T : Set.Icc (0 : ℝ) 1 → X, Measurable T ∧
      ∀ ⦃B : Set X⦄, MeasurableSet B →
        (volume : Measure (Set.Icc (0 : ℝ) 1)) (T ⁻¹' B) = ν B := by
  obtain ⟨T, hT_meas, hT_map⟩ := exists_measurable_unitInterval_map_eq ν
  refine ⟨T, hT_meas, fun B hB ↦ ?_⟩
  rw [← hT_map, Measure.map_apply hT_meas hB]

/-- Every bundled Borel probability measure $\nu \in \mathcal{P}(X)$ on a compact metrizable space
$X$ is the pushforward of Lebesgue measure restricted to $[0, 1]$ along a Borel measurable map
$T : \mathbb{R} \to X$. -/
theorem exists_measurable_map_Icc_eq_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : ProbabilityMeasure X) :
    ∃ T : ℝ → X,
      Measurable T ∧ (volume.restrict (Set.Icc (0 : ℝ) 1)).map T = (ν : Measure X) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : Nonempty X := ν.nonempty
  exact exists_measurable_map_Icc_eq_of_compactSpace (ν : Measure X)

end ProbabilityRealization

/-! ### Explicit compatible product metric on $\mathbb{D}^{\mathbb{N}}$ -/

section UnitDiskSeqMetric

/-- Explicit compatible metric on the countable product `ℕ → Metric.closedBall (0 : ℂ) 1` of
closed complex unit disks, given by
$d(y, z) = \sum_{n=0}^{\infty} 2^{-(n+1)} \min(1, \|y_n - z_n\|)$. -/
noncomputable def unitDiskSeqDist (y z : ℕ → Metric.closedBall (0 : ℂ) 1) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖

theorem unitDiskSeqDist_def (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    unitDiskSeqDist y z = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖ :=
  rfl

private lemma summable_inv_two_pow_succ : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) := by
  refine (summable_geometric_two.mul_left (2 : ℝ)⁻¹).congr fun n ↦ ?_
  simp [pow_succ']

private lemma tsum_inv_two_pow_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) = fun n : ℕ ↦ (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n := by
    ext n
    ring
  rw [h, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- The series defining `unitDiskSeqDist y z` is summable for all sequences
$y, z \in \mathbb{D}^{\mathbb{N}}$. -/
theorem summable_unitDiskSeqDist_term (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖ := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (norm_nonneg _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    summable_inv_two_pow_succ

@[simp, grind =]
theorem unitDiskSeqDist_self (y : ℕ → Metric.closedBall (0 : ℂ) 1) :
    unitDiskSeqDist y y = 0 := by
  simp [unitDiskSeqDist]

/-- Nonnegativity of the product metric `unitDiskSeqDist` on $\mathbb{D}^{\mathbb{N}}$. -/
theorem unitDiskSeqDist_nonneg (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    0 ≤ unitDiskSeqDist y z :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (norm_nonneg _))

/-- Uniform upper bound $d(y, z) \le 1$ for `unitDiskSeqDist` on $\mathbb{D}^{\mathbb{N}}$. -/
theorem unitDiskSeqDist_le_one (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    unitDiskSeqDist y z ≤ 1 := by
  calc
    unitDiskSeqDist y z
      ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) :=
        (summable_unitDiskSeqDist_term y z).tsum_le_tsum
          (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
          summable_inv_two_pow_succ
    _ = 1 := tsum_inv_two_pow_succ

/-- Symmetry of the product metric `unitDiskSeqDist` on $\mathbb{D}^{\mathbb{N}}$. -/
theorem unitDiskSeqDist_comm (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    unitDiskSeqDist y z = unitDiskSeqDist z y := by
  simp_rw [unitDiskSeqDist, norm_sub_rev]

private lemma min_one_norm_sub_triangle (a b c : ℂ) :
    min 1 ‖a - c‖ ≤ min 1 ‖a - b‖ + min 1 ‖b - c‖ := by
  have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  rcases le_total 1 ‖a - b‖ with hab | hab
  · calc
      min 1 ‖a - c‖ ≤ 1 := min_le_left _ _
      _ = min 1 ‖a - b‖ + 0 := by rw [min_eq_left hab, add_zero]
      _ ≤ min 1 ‖a - b‖ + min 1 ‖b - c‖ :=
        add_le_add le_rfl (le_min zero_le_one (norm_nonneg _))
  · rcases le_total 1 ‖b - c‖ with hbc | hbc
    · calc
        min 1 ‖a - c‖ ≤ 1 := min_le_left _ _
        _ = 0 + min 1 ‖b - c‖ := by rw [min_eq_left hbc, zero_add]
        _ ≤ min 1 ‖a - b‖ + min 1 ‖b - c‖ :=
          add_le_add (le_min zero_le_one (norm_nonneg _)) le_rfl
    · calc
        min 1 ‖a - c‖ ≤ ‖a - c‖ := min_le_right _ _
        _ ≤ ‖a - b‖ + ‖b - c‖ := htri
        _ = min 1 ‖a - b‖ + min 1 ‖b - c‖ := by rw [min_eq_right hab, min_eq_right hbc]

/-- Triangle inequality for the product metric `unitDiskSeqDist` on $\mathbb{D}^{\mathbb{N}}$. -/
theorem unitDiskSeqDist_triangle (x y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    unitDiskSeqDist x z ≤ unitDiskSeqDist x y + unitDiskSeqDist y z := by
  have hle : ∀ n : ℕ,
      (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(x n : ℂ) - (z n : ℂ)‖ ≤
        (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(x n : ℂ) - (y n : ℂ)‖ +
          (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖ := fun n ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (min_one_norm_sub_triangle _ _ _) (by positivity)
  calc
    unitDiskSeqDist x z
      ≤ ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(x n : ℂ) - (y n : ℂ)‖ +
          (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖) :=
        (summable_unitDiskSeqDist_term x z).tsum_le_tsum hle
          ((summable_unitDiskSeqDist_term x y).add (summable_unitDiskSeqDist_term y z))
    _ = unitDiskSeqDist x y + unitDiskSeqDist y z :=
        (summable_unitDiskSeqDist_term x y).tsum_add (summable_unitDiskSeqDist_term y z)

/-- Each weighted coordinate term is bounded above by the total distance `unitDiskSeqDist y z`. -/
theorem min_norm_sub_le_unitDiskSeqDist (y z : ℕ → Metric.closedBall (0 : ℂ) 1) (n : ℕ) :
    (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖ ≤ unitDiskSeqDist y z :=
  (summable_unitDiskSeqDist_term y z).le_tsum n fun _ _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (norm_nonneg _))

/-- `unitDiskSeqDist y z` vanishes if and only if $y = z$. -/
@[simp, grind =]
theorem unitDiskSeqDist_eq_zero_iff {y z : ℕ → Metric.closedBall (0 : ℂ) 1} :
    unitDiskSeqDist y z = 0 ↔ y = z := by
  refine ⟨fun h ↦ funext fun n ↦ Subtype.ext ?_, fun h ↦ h ▸ unitDiskSeqDist_self y⟩
  have hterm : (2 : ℝ)⁻¹ ^ (n + 1) * min 1 ‖(y n : ℂ) - (z n : ℂ)‖ ≤ 0 :=
    (min_norm_sub_le_unitDiskSeqDist y z n).trans h.le
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have hmin : min 1 ‖(y n : ℂ) - (z n : ℂ)‖ ≤ 0 :=
    nonpos_of_mul_nonpos_right hterm hpos
  rcases min_le_iff.mp hmin with h1 | hnorm
  · linarith
  · exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- `unitDiskSeqDist` is jointly continuous with respect to the product topology on
$\mathbb{D}^{\mathbb{N}} \times \mathbb{D}^{\mathbb{N}}$. -/
theorem continuous_unitDiskSeqDist :
    Continuous fun p : (ℕ → Metric.closedBall (0 : ℂ) 1) ×
      (ℕ → Metric.closedBall (0 : ℂ) 1) ↦ unitDiskSeqDist p.1 p.2 := by
  refine continuous_tsum (fun n ↦ ?_) summable_inv_two_pow_succ (fun n p ↦ ?_)
  · fun_prop
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_min zero_le_one (norm_nonneg _)))]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- A subset of $\mathbb{D}^{\mathbb{N}}$ is open in the product topology if and only if it is a
union of open `unitDiskSeqDist`-balls around each of its points. -/
theorem isOpen_iff_unitDiskSeqDist (s : Set (ℕ → Metric.closedBall (0 : ℂ) 1)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, unitDiskSeqDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
  · have hnhds : s ∈ 𝓝 x := hs.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, htf, hts⟩ := hnhds
    choose r hr_pos hr_sub using fun i ↦ Metric.mem_nhds_iff.mp (htf i)
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact ⟨1, zero_lt_one, fun y _ ↦ hts (by simp)⟩
    · let ε : ℝ := I.inf' hI fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) * min 1 (r i)
      have hε_pos : 0 < ε :=
        (Finset.lt_inf'_iff hI).mpr fun i _ ↦
          mul_pos (by positivity) (lt_min zero_lt_one (hr_pos i))
      refine ⟨ε, hε_pos, fun y hy ↦ hts fun i hi ↦ hr_sub i ?_⟩
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hle_ε : ε ≤ (2 : ℝ)⁻¹ ^ (i + 1) * min 1 (r i) := Finset.inf'_le _ hi'
      have hterm_lt :
          (2 : ℝ)⁻¹ ^ (i + 1) * min 1 ‖(x i : ℂ) - (y i : ℂ)‖ <
            (2 : ℝ)⁻¹ ^ (i + 1) * min 1 (r i) :=
        (min_norm_sub_le_unitDiskSeqDist x y i).trans_lt (hy.trans_le hle_ε)
      have hmin_lt : min 1 ‖(x i : ℂ) - (y i : ℂ)‖ < min 1 (r i) :=
        lt_of_mul_lt_mul_left hterm_lt (by positivity)
      have hlt_one : ‖(x i : ℂ) - (y i : ℂ)‖ < 1 := by
        by_contra! hge
        have h1 : (1 : ℝ) < min 1 (r i) := by rwa [min_eq_left hge] at hmin_lt
        exact lt_irrefl (1 : ℝ) (h1.trans_le (min_le_left _ _))
      have hnorm_lt : ‖(x i : ℂ) - (y i : ℂ)‖ < r i := by
        rw [min_eq_right hlt_one.le] at hmin_lt
        exact hmin_lt.trans_le (min_le_right _ _)
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      exact hnorm_lt
  · obtain ⟨ε, hε, hsub⟩ := h x hx
    have hcont : Continuous (fun y ↦ unitDiskSeqDist x y) :=
      continuous_unitDiskSeqDist.comp (continuous_const.prodMk continuous_id)
    have hopen : IsOpen {y | unitDiskSeqDist x y < ε} := isOpen_Iio.preimage hcont
    exact Filter.mem_of_superset (hopen.mem_nhds (by simpa using hε)) hsub

/-- Bundled `MetricSpace` structure on `ℕ → Metric.closedBall (0 : ℂ) 1` with distance
`unitDiskSeqDist` whose induced topology coincides definitionally with the product topology. -/
@[instance_reducible]
noncomputable def unitDiskSeqMetricSpace :
    MetricSpace (ℕ → Metric.closedBall (0 : ℂ) 1) :=
  MetricSpace.ofDistTopology unitDiskSeqDist
    unitDiskSeqDist_self
    unitDiskSeqDist_comm
    unitDiskSeqDist_triangle
    isOpen_iff_unitDiskSeqDist
    (fun _ _ h ↦ unitDiskSeqDist_eq_zero_iff.mp h)

@[simp]
theorem unitDiskSeqMetricSpace_dist (y z : ℕ → Metric.closedBall (0 : ℂ) 1) :
    @Dist.dist _ unitDiskSeqMetricSpace.toDist y z = unitDiskSeqDist y z :=
  rfl

/-- The topology induced by `unitDiskSeqMetricSpace` equals the product topology on
`ℕ → Metric.closedBall (0 : ℂ) 1`. -/
theorem unitDiskSeqMetricSpace_toTopologicalSpace :
    unitDiskSeqMetricSpace.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  rfl

/-- Convergence in the product topology on $\mathbb{D}^{\mathbb{N}}$ is equivalent to convergence
to zero of `unitDiskSeqDist`. -/
theorem tendsto_iff_unitDiskSeqDist_tendsto_zero {α : Type*} {l : Filter α}
    {f : α → ℕ → Metric.closedBall (0 : ℂ) 1} {z : ℕ → Metric.closedBall (0 : ℂ) 1} :
    Tendsto f l (𝓝 z) ↔ Tendsto (fun i ↦ unitDiskSeqDist (f i) z) l (𝓝 0) :=
  @tendsto_iff_dist_tendsto_zero _ α unitDiskSeqMetricSpace.toPseudoMetricSpace f l z

/-- Convergence to zero of `unitDiskSeqDist` is equivalent to coordinatewise convergence in
$\mathbb{D}$. -/
theorem tendsto_unitDiskSeqDist_zero_iff_forall_tendsto {α : Type*} {l : Filter α}
    {f : α → ℕ → Metric.closedBall (0 : ℂ) 1} {z : ℕ → Metric.closedBall (0 : ℂ) 1} :
    Tendsto (fun i ↦ unitDiskSeqDist (f i) z) l (𝓝 0) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ f i n) l (𝓝 (z n)) := by
  rw [← tendsto_iff_unitDiskSeqDist_tendsto_zero, tendsto_pi_nhds]

end UnitDiskSeqMetric

/-! ### Closed and compact moment sets $\mathcal{C}_{jk}$ on $Z_{\mathbb{K}}$ -/

section UnitBallMomentSet

/-- The moment set $\mathcal{C}_{jk}(c)$ of Borel probability measures $\nu$ on the unit-ball
sequence space $Z_{\mathbb{K}} = \{z \in \mathbb{K} : \|z\| \le 1\}^{\mathbb{N}}$ satisfying
$\int_{Z_{\mathbb{K}}} z_j \overline{z_k}\,d\nu(z) = c$. -/
def unitBallMomentSet (𝕜 : Type*) [RCLike 𝕜] (j k : ℕ) (c : 𝕜) :
    Set (ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)) :=
  {ν | ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) = c}

theorem unitBallMomentSet_def (𝕜 : Type*) [RCLike 𝕜] (j k : ℕ) (c : 𝕜) :
    unitBallMomentSet 𝕜 j k c =
      {ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1) |
        ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) = c} :=
  rfl

@[simp, grind =]
theorem mem_unitBallMomentSet_iff {𝕜 : Type*} [RCLike 𝕜] {j k : ℕ} {c : 𝕜}
    {ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)} :
    ν ∈ unitBallMomentSet 𝕜 j k c ↔
      ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) = c :=
  Iff.rfl

private lemma norm_coord_mul_star_le_one {𝕜 : Type*} [RCLike 𝕜]
    (z : ℕ → Metric.closedBall (0 : 𝕜) 1) (j k : ℕ) :
    ‖(z j : 𝕜) * star (z k : 𝕜)‖ ≤ 1 := by
  rw [norm_mul, norm_star]
  have hj : ‖(z j : 𝕜)‖ ≤ 1 := mem_closedBall_zero_iff.mp (z j).2
  have hk : ‖(z k : 𝕜)‖ ≤ 1 := mem_closedBall_zero_iff.mp (z k).2
  exact (mul_le_of_le_one_right (norm_nonneg _) hk).trans hj

/-- For every Borel finite measure $\mu$ on $Z_{\mathbb{K}}$ and indices $j, k \in \mathbb{N}$, the
coordinate correlation function $z \mapsto z_j \overline{z_k}$ is Bochner integrable. -/
theorem integrable_coord_mul_star {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) [IsFiniteMeasure μ] (j k : ℕ) :
    Integrable (fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦ (z j : 𝕜) * star (z k : 𝕜)) μ := by
  have hcont : Continuous fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦ (z j : 𝕜) * star (z k : 𝕜) := by
    fun_prop
  exact Integrable.of_bound hcont.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ norm_coord_mul_star_le_one z j k)

/-- The moment functional $\nu \mapsto \int_{Z_{\mathbb{K}}} z_j \overline{z_k}\,d\nu(z)$ is
continuous with respect to weak convergence on $\mathcal{P}(Z_{\mathbb{K}})$. -/
theorem continuous_integral_coord_mul_star (𝕜 : Type*) [RCLike 𝕜] (j k : ℕ) :
    Continuous fun ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1) ↦
      ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) := by
  let g : BoundedContinuousFunction (ℕ → Metric.closedBall (0 : 𝕜) 1) 𝕜 :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦ (z j : 𝕜) * star (z k : 𝕜))
      (by fun_prop) 1 (fun z ↦ norm_coord_mul_star_le_one z j k)
  change Continuous fun ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1) ↦
    ∫ z, g z ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1))
  rw [continuous_iff_continuousAt]
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp
    continuous_id.continuousAt g

/-- Every moment set $\mathcal{C}_{jk}(c)$ is closed in the topology of weak convergence on
$\mathcal{P}(Z_{\mathbb{K}})$. -/
theorem isClosed_unitBallMomentSet (𝕜 : Type*) [RCLike 𝕜] (j k : ℕ) (c : 𝕜) :
    IsClosed (unitBallMomentSet 𝕜 j k c) :=
  isClosed_eq (continuous_integral_coord_mul_star 𝕜 j k) continuous_const

/-- Every moment set $\mathcal{C}_{jk}(c)$ is compact in $\mathcal{P}(Z_{\mathbb{K}})$. -/
theorem isCompact_unitBallMomentSet (𝕜 : Type*) [RCLike 𝕜] (j k : ℕ) (c : 𝕜) :
    IsCompact (unitBallMomentSet 𝕜 j k c) :=
  (isClosed_unitBallMomentSet 𝕜 j k c).isCompact

/-- Finite intersections of moment sets
$\bigcap_{j \in F} \bigcap_{k \in F} \mathcal{C}_{jk}(h_{jk})$ are closed in
$\mathcal{P}(Z_{\mathbb{K}})$. -/
theorem isClosed_biInter_unitBallMomentSet (𝕜 : Type*) [RCLike 𝕜] (F : Finset ℕ)
    (h : ℕ → ℕ → 𝕜) :
    IsClosed (⋂ j ∈ F, ⋂ k ∈ F, unitBallMomentSet 𝕜 j k (h j k)) :=
  isClosed_biInter fun j _ ↦ isClosed_biInter fun k _ ↦ isClosed_unitBallMomentSet 𝕜 j k (h j k)

/-- Finite intersections of moment sets
$\bigcap_{j \in F} \bigcap_{k \in F} \mathcal{C}_{jk}(h_{jk})$ are compact in
$\mathcal{P}(Z_{\mathbb{K}})$. -/
theorem isCompact_biInter_unitBallMomentSet (𝕜 : Type*) [RCLike 𝕜] (F : Finset ℕ)
    (h : ℕ → ℕ → 𝕜) :
    IsCompact (⋂ j ∈ F, ⋂ k ∈ F, unitBallMomentSet 𝕜 j k (h j k)) :=
  (isClosed_biInter_unitBallMomentSet 𝕜 F h).isCompact

/-- Membership of a Dirac probability measure in `unitBallMomentSet` reduces to coordinate product
equality. -/
@[grind =]
theorem dirac_mem_unitBallMomentSet_iff {𝕜 : Type*} [RCLike 𝕜]
    (z₀ : ℕ → Metric.closedBall (0 : 𝕜) 1) (j k : ℕ) (c : 𝕜) :
    (Measure.dirac z₀).toProbabilityMeasure ∈ unitBallMomentSet 𝕜 j k c ↔
      (z₀ j : 𝕜) * star (z₀ k : 𝕜) = c := by
  rw [mem_unitBallMomentSet_iff, Measure.coe_toProbabilityMeasure, integral_dirac]

/-- Every realizable moment $c$ in $\mathcal{C}_{jk}(c)$ satisfies $\|c\| \le 1$. -/
theorem norm_le_one_of_mem_unitBallMomentSet {𝕜 : Type*} [RCLike 𝕜] {j k : ℕ} {c : 𝕜}
    {ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)}
    (hν : ν ∈ unitBallMomentSet 𝕜 j k c) : ‖c‖ ≤ 1 := by
  let Z := ℕ → Metric.closedBall (0 : 𝕜) 1
  rw [← mem_unitBallMomentSet_iff.mp hν]
  calc
    ‖∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure Z)‖
      ≤ ∫ z, ‖(z j : 𝕜) * star (z k : 𝕜)‖ ∂(ν : Measure Z) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (1 : ℝ) ∂(ν : Measure Z) :=
        integral_mono (integrable_coord_mul_star (ν : Measure Z) j k).norm (integrable_const 1)
          fun z ↦ norm_coord_mul_star_le_one z j k
    _ = 1 := by simp

/-- If $\|c\| > 1$, the moment set $\mathcal{C}_{jk}(c)$ is empty. -/
theorem unitBallMomentSet_eq_empty_of_one_lt_norm {𝕜 : Type*} [RCLike 𝕜] (j k : ℕ) {c : 𝕜}
    (hc : 1 < ‖c‖) : unitBallMomentSet 𝕜 j k c = ∅ := by
  ext ν
  simp only [mem_empty_iff_false, iff_false]
  intro hν
  exact hc.not_ge (norm_le_one_of_mem_unitBallMomentSet hν)

/-- Conjugate symmetry of moment sets: $\nu \in \mathcal{C}_{kj}(\overline{c})$ if and only if
$\nu \in \mathcal{C}_{jk}(c)$. -/
theorem mem_unitBallMomentSet_symm_iff {𝕜 : Type*} [RCLike 𝕜] {j k : ℕ} {c : 𝕜}
    {ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)} :
    ν ∈ unitBallMomentSet 𝕜 k j (star c) ↔ ν ∈ unitBallMomentSet 𝕜 j k c := by
  let Z := ℕ → Metric.closedBall (0 : 𝕜) 1
  simp only [mem_unitBallMomentSet_iff]
  have hstar :
      (∫ z, (z k : 𝕜) * star (z j : 𝕜) ∂(ν : Measure Z)) =
        star (∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure Z)) := by
    have hfun :
        (fun z : Z ↦ (z k : 𝕜) * star (z j : 𝕜)) =
          fun z ↦ (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap
            ((z j : 𝕜) * star (z k : 𝕜)) := by
      ext z
      simp [mul_comm]
    rw [hfun, ContinuousLinearMap.integral_comp_comm _ (integrable_coord_mul_star _ j k)]
    simp
  rw [hstar, star_inj]

end UnitBallMomentSet

/-! ### Zero-extension $\iota_F$, finite-set laws $\nu_F$, and $L^\infty([0, 1])$ realization -/

section ZeroExtensionAndRealization

/-- Zero-extension map $\iota_F : B_{\mathbb{K}}^F \to Z_{\mathbb{K}}$ that preserves coordinates
in $F$ and sets every coordinate outside $F$ equal to $0$. -/
def extendUnitBallFinset {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) : ℕ → Metric.closedBall (0 : 𝕜) 1 :=
  fun n ↦ if hn : n ∈ F then z ⟨n, hn⟩ else ⟨0, by simp⟩

theorem extendUnitBallFinset_def {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) :
    extendUnitBallFinset F z = fun n ↦ if hn : n ∈ F then z ⟨n, hn⟩ else ⟨0, by simp⟩ :=
  rfl

theorem extendUnitBallFinset_apply {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) (n : ℕ) :
    extendUnitBallFinset F z n = if hn : n ∈ F then z ⟨n, hn⟩ else ⟨0, by simp⟩ :=
  rfl

@[simp, grind =]
theorem extendUnitBallFinset_of_mem {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) {n : ℕ} (hn : n ∈ F) :
    extendUnitBallFinset F z n = z ⟨n, hn⟩ := by
  simp [extendUnitBallFinset, hn]

@[simp, grind =]
theorem extendUnitBallFinset_of_notMem {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) {n : ℕ} (hn : n ∉ F) :
    extendUnitBallFinset F z n = ⟨0, by simp⟩ := by
  simp [extendUnitBallFinset, hn]

theorem extendUnitBallFinset_coe {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ)
    (z : F → Metric.closedBall (0 : 𝕜) 1) (j : F) :
    extendUnitBallFinset F z j.1 = z j := by
  simp

/-- The zero-extension map `extendUnitBallFinset F` is continuous in the product topologies. -/
@[fun_prop]
theorem continuous_extendUnitBallFinset {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ) :
    Continuous (extendUnitBallFinset (𝕜 := 𝕜) F) := by
  refine continuous_pi fun n ↦ ?_
  by_cases hn : n ∈ F
  · simpa [extendUnitBallFinset, hn] using continuous_apply (⟨n, hn⟩ : F)
  · simpa [extendUnitBallFinset, hn] using continuous_const

/-- The zero-extension map `extendUnitBallFinset F` is Borel measurable. -/
@[fun_prop]
theorem measurable_extendUnitBallFinset {𝕜 : Type*} [RCLike 𝕜] (F : Finset ℕ) :
    Measurable (extendUnitBallFinset (𝕜 := 𝕜) F) :=
  (continuous_extendUnitBallFinset F).measurable

/-- Pushing a probability measure $\eta$ on $B_{\mathbb{K}}^F$ forward along $\iota_F$ preserves
all pairwise second moments for indices $j, k \in F$. -/
theorem integral_coord_mul_star_map_extendUnitBallFinset {𝕜 : Type*} [RCLike 𝕜]
    (F : Finset ℕ) (η : ProbabilityMeasure (F → Metric.closedBall (0 : 𝕜) 1)) (j k : F) :
    ∫ z, (z j.1 : 𝕜) * star (z k.1 : 𝕜)
        ∂((η.map (extendUnitBallFinset F)) : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) =
      ∫ w, (w j : 𝕜) * star (w k : 𝕜)
        ∂(η : Measure (F → Metric.closedBall (0 : 𝕜) 1)) := by
  have hcont : Continuous fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦
      (z j.1 : 𝕜) * star (z k.1 : 𝕜) := by
    fun_prop
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_extendUnitBallFinset F).aemeasurable hcont.aestronglyMeasurable]
  simp

/-- Pushing a probability measure $\eta$ on $B_{\mathbb{K}}^F$ forward along $\iota_F$ annihilates
pairwise second moments whenever either index lies outside $F$. -/
theorem integral_coord_mul_star_map_extendUnitBallFinset_of_notMem {𝕜 : Type*} [RCLike 𝕜]
    (F : Finset ℕ) (η : ProbabilityMeasure (F → Metric.closedBall (0 : 𝕜) 1)) {j k : ℕ}
    (hjk : j ∉ F ∨ k ∉ F) :
    ∫ z, (z j : 𝕜) * star (z k : 𝕜)
        ∂((η.map (extendUnitBallFinset F)) : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) = 0 := by
  have hcont : Continuous fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦
      (z j : 𝕜) * star (z k : 𝕜) := by
    fun_prop
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_extendUnitBallFinset F).aemeasurable hcont.aestronglyMeasurable]
  rcases hjk with hj | hk
  · simp [hj]
  · simp [hk]

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩

private lemma indicator_closedBall_mem {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    (Metric.closedBall (0 : 𝕜) 1).indicator id w ∈ Metric.closedBall (0 : 𝕜) 1 := by
  by_cases hw : w ∈ Metric.closedBall (0 : 𝕜) 1
  · simpa [Set.indicator_of_mem hw] using hw
  · simp [Set.indicator_of_notMem hw]

/-- Given a finite index set $F \subseteq \mathbb{N}$ and a family $(a_j)_{j \in F}$ in the closed
unit ball of $L^\infty([0, 1]; \mathbb{K})$ whose $L^2([0, 1])$ correlations equal $h_{jk}$, there
exists a Borel probability measure $\nu \in \mathcal{P}(Z_{\mathbb{K}})$ lying in
$\mathcal{C}_{jk}(h_{jk})$ for all $j, k \in F$. -/
theorem exists_mem_unitBallMomentSet_of_finset_lp {𝕜 : Type*} [RCLike 𝕜]
    (F : Finset ℕ) (h : ℕ → ℕ → 𝕜)
    (a : F → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ha_norm : ∀ j : F, ‖a j‖ ≤ 1)
    (ha_int : ∀ j k : F,
      ∫ t in Set.Icc (0 : ℝ) 1, (a j : ℝ → 𝕜) t * star ((a k : ℝ → 𝕜) t) = h j.1 k.1) :
    ∃ ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1),
      ∀ j ∈ F, ∀ k ∈ F, ν ∈ unitBallMomentSet 𝕜 j k (h j k) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_Icc
  let clamp : 𝕜 → Metric.closedBall (0 : 𝕜) 1 :=
    fun w ↦ ⟨(Metric.closedBall (0 : 𝕜) 1).indicator id w, indicator_closedBall_mem w⟩
  have hclamp_meas : Measurable clamp :=
    (measurable_id.indicator measurableSet_closedBall).subtype_mk
  let Φ : ℝ → F → Metric.closedBall (0 : 𝕜) 1 :=
    fun t j ↦ clamp ((a j : ℝ → 𝕜) t)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun j ↦ hclamp_meas.comp (Lp.stronglyMeasurable (a j)).measurable
  have hΦ_ae : ∀ j : F, (fun t ↦ (Φ t j : 𝕜)) =ᵐ[μ] (a j : ℝ → 𝕜) := fun j ↦ by
    have hbound : ∀ᵐ t ∂μ, ‖(a j : ℝ → 𝕜) t‖ ≤ lpNorm (a j : ℝ → 𝕜) ⊤ μ :=
      ae_le_lpNorm_exponent_top (Lp.memLp (a j))
    filter_upwards [hbound] with t ht
    have ht1 : ‖(a j : ℝ → 𝕜) t‖ ≤ 1 := ht.trans (ha_norm j)
    have hmem : (a j : ℝ → 𝕜) t ∈ Metric.closedBall (0 : 𝕜) 1 :=
      mem_closedBall_zero_iff.mpr ht1
    simp [Φ, clamp, Set.indicator_of_mem hmem]
  let η : ProbabilityMeasure (F → Metric.closedBall (0 : 𝕜) 1) := ⟨μ.map Φ, inferInstance⟩
  let ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1) :=
    η.map (extendUnitBallFinset F)
  refine ⟨ν, fun j hj k hk ↦ ?_⟩
  let j' : F := ⟨j, hj⟩
  let k' : F := ⟨k, hk⟩
  rw [mem_unitBallMomentSet_iff]
  change ∫ z, (z j'.1 : 𝕜) * star (z k'.1 : 𝕜)
      ∂((η.map (extendUnitBallFinset F)) : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) =
    h j'.1 k'.1
  rw [integral_coord_mul_star_map_extendUnitBallFinset F η j' k']
  have hcont_F : Continuous fun w : F → Metric.closedBall (0 : 𝕜) 1 ↦
      (w j' : 𝕜) * star (w k' : 𝕜) := by
    fun_prop
  change ∫ w, (w j' : 𝕜) * star (w k' : 𝕜) ∂(μ.map Φ) = h j'.1 k'.1
  rw [integral_map hΦ_meas.aemeasurable hcont_F.aestronglyMeasurable]
  have hmul_ae :
      (fun t ↦ (Φ t j' : 𝕜) * star (Φ t k' : 𝕜)) =ᵐ[μ]
        fun t ↦ (a j' : ℝ → 𝕜) t * star ((a k' : ℝ → 𝕜) t) := by
    filter_upwards [hΦ_ae j', hΦ_ae k'] with t htj htk
    rw [htj, htk]
  rw [integral_congr_ae hmul_ae]
  exact ha_int j' k'

/-- Every Borel probability measure $\nu \in \mathcal{P}(Z_{\mathbb{K}})$ admits a sequence of
Borel measurable functions $f_j : \mathbb{R} \to \mathbb{K}$ uniformly bounded by $1$ everywhere
whose $L^2([0, 1])$ correlations reproduce all second moments of $\nu$. -/
theorem exists_bounded_measurable_of_probabilityMeasure {𝕜 : Type*} [RCLike 𝕜]
    (ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)) :
    ∃ f : ℕ → ℝ → 𝕜,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k, ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) =
        ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) := by
  obtain ⟨T, hT_meas, hT_map⟩ := exists_measurable_map_Icc_eq_probabilityMeasure ν
  refine ⟨fun j t ↦ (T t j : 𝕜),
    fun j ↦ measurable_subtype_coe.comp ((measurable_pi_apply j).comp hT_meas),
    fun j t ↦ mem_closedBall_zero_iff.mp (T t j).2,
    fun j k ↦ ?_⟩
  have hcont : Continuous fun z : ℕ → Metric.closedBall (0 : 𝕜) 1 ↦
      (z j : 𝕜) * star (z k : 𝕜) := by
    fun_prop
  rw [← hT_map, integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable]

/-- Every Borel probability measure $\nu \in \mathcal{P}(Z_{\mathbb{K}})$ admits a sequence of
elements $f_j$ in the closed unit ball of $L^\infty([0, 1]; \mathbb{K})$ whose pairwise products
$t \mapsto f_j(t)\overline{f_k(t)}$ are Lebesgue integrable on $[0, 1]$ and reproduce all second
moments of $\nu$. -/
theorem exists_lp_top_of_probabilityMeasure {𝕜 : Type*} [RCLike 𝕜]
    (ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j k, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k, ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) =
        ∫ z, (z j : 𝕜) * star (z k : 𝕜) ∂(ν : Measure (ℕ → Metric.closedBall (0 : 𝕜) 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_Icc
  obtain ⟨g, hg_meas, hg_norm, hg_int⟩ := exists_bounded_measurable_of_probabilityMeasure ν
  have hg_memLp : ∀ j, MemLp (g j) ⊤ μ := fun j ↦
    memLp_top_of_bound (hg_meas j).aestronglyMeasurable 1 (Eventually.of_forall (hg_norm j))
  let f : ℕ → Lp 𝕜 ⊤ μ := fun j ↦ (hg_memLp j).toLp (g j)
  refine ⟨f, fun j ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · have hae : ∀ᵐ t ∂μ, ‖(f j : ℝ → 𝕜) t‖ ≤ 1 := by
      filter_upwards [(hg_memLp j).coeFn_toLp] with t ht
      rw [ht]
      exact hg_norm j t
    simpa using Lp.norm_le_of_ae_bound (f := f j) zero_le_one hae
  · have hg_mul_int : Integrable (fun t ↦ g j t * star (g k t)) μ := by
      have hg_star : Measurable fun t ↦ star (g k t) :=
        continuous_star.measurable.comp (hg_meas k)
      refine Integrable.of_bound ((hg_meas j).mul hg_star).aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg_norm k t)).trans (hg_norm j t)
    have hmul_ae :
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) =ᵐ[μ]
          fun t ↦ g j t * star (g k t) := by
      filter_upwards [(hg_memLp j).coeFn_toLp, (hg_memLp k).coeFn_toLp] with t htj htk
      rw [htj, htk]
    exact hg_mul_int.congr hmul_ae.symm
  · have hmul_ae :
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) =ᵐ[μ]
          fun t ↦ g j t * star (g k t) := by
      filter_upwards [(hg_memLp j).coeFn_toLp, (hg_memLp k).coeFn_toLp] with t htj htk
      rw [htj, htk]
    rw [integral_congr_ae hmul_ae, hg_int j k]

end ZeroExtensionAndRealization

end MeasureTheory

end Papers.arxiv_2608_12280
