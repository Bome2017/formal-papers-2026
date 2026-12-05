module

/- Source paper attribution (adapted work):
   Authors: Sorina Barza and Martin Lind.
   Title: "Eliminating positive-measure level sets by small Lipschitz perturbations",
   arXiv:2607.02348v1 (https://arxiv.org/abs/2607.02348).
   Copyright © 2026 Sorina Barza, Martin Lind. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2607_02348.ConstructivePerturbation
public import Papers.arxiv_2607_02348.Rearrangement

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Eliminating Positive-Measure Level Sets by Small Lipschitz Perturbations

This module formalizes the Baire category density proof and main approximation theorem from
Section 1 and Section 2 of `arXiv:2607.02348v1` (*Eliminating positive-measure level sets by
small Lipschitz perturbations* by Sorina Barza and Martin Lind), together with its consequences for
non-increasing rearrangements and concrete non-vacuity benchmarks on `[0, 1]`, proved in Lean with
standard axioms.

First, on the complete metric space `C(Set.Icc a b, ℝ)` equipped with the supremum metric, we
define the closed `ε`-Lipschitz ball `lipschitzBall a b ε` (`X_ε`) and prove it is closed. For a
continuous function `f : C(Set.Icc a b, ℝ)`, we introduce the level-set strata
`largeLevelSetStratum f ε m` (`F_m`), consisting of perturbations `g ∈ lipschitzBall a b ε` for
which some fiber of `f + g` has Lebesgue measure at least `1 / m`. We prove that each `F_m` is
closed in `C(Set.Icc a b, ℝ)` for all `m > 0` and has empty interior inside `lipschitzBall a b ε`
whenever `a < b` and `ε > 0`, using the constructive tent perturbation
`exists_continuousMap_lipschitz_eq_and_norm_le` after radially contracting `g₀` away from the
boundary of `lipschitzBall a b ε`.

Second, applying the Baire category theorem to `lipschitzBall a b ε`, we show that perturbations
eliminating all positive-measure level sets are dense in `lipschitzBall a b ε` (`a < b`, `ε > 0`).
From this density theorem (together with the degenerate `b ≤ a` guard and McShane--Whitney
extension `Metric.IsLipschitz.exists_extension_lipschitzSeminorm_eq`), we deduce Theorem 1.1 in
three equivalent forms: the function-valued interval formulation, the bundled `C(Set.Icc a b, ℝ)`
formulation, and the ambient `ℝ → ℝ` formulation for maps `ContinuousOn f (Set.Icc a b)`.

Third, we establish the immediate rearrangement corollaries of Theorem 1.1:
every continuous function on a nondegenerate compact interval `[a, b]` admits an arbitrarily small
Lipschitz perturbation whose decreasing rearrangement (both in the subspace-comap and
`intervalRearrangement` formulations) is strictly decreasing. Finally, we exhibit an
intended-domain witness on `twoPlateauUnit` showing that the unperturbed function fails to have a
strictly decreasing rearrangement while small Lipschitz perturbations simultaneously eliminate all
positive-measure level sets and restore strict decrease.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2607_02348`:

* `lipschitzBall`, `lipschitzBall_def`, `mem_lipschitzBall_iff`, `zero_mem_lipschitzBall`,
  `isClosed_lipschitzBall`: closed `ε`-Lipschitz ball in `C(Set.Icc a b, ℝ)`.
* `largeLevelSetStratum`, `largeLevelSetStratum_def`, `mem_largeLevelSetStratum_iff`,
  `largeLevelSetStratum_subset_lipschitzBall`, `isClosed_largeLevelSetStratum`,
  `interior_preimage_largeLevelSetStratum_eq_empty`: `1 / m` level-set strata, closedness, and
  empty interior in `lipschitzBall a b ε`.
* `min_div_lipschitzSeminorm_smul_idIccUnit_eq_zero`: `[0, 1]` boundary witness showing that
  `ε - Metric.lipschitzSeminorm ⇑g₀` vanishes on `ε • idIccUnit ∈ lipschitzBall 0 1 ε`.
* `dense_zeroLevelMeasure_in_lipschitzBall`: Baire category density of zero-level-measure
  perturbations in `lipschitzBall a b ε`.
* `exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero`,
  `exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero`,
  `exists_isLipschitz_real_volume_Icc_levelSet_eq_zero`: main approximation theorem
  (Theorem 1.1) in interval-function, `C(Set.Icc a b, ℝ)`, and ambient `ℝ → ℝ` forms.
* `exists_isLipschitz_strictAntiOn_comap_decreasingRearrangement`,
  `exists_isLipschitz_strictAntiOn_intervalRearrangement`: rearrangement corollaries producing
  strictly decreasing rearrangements after arbitrarily small Lipschitz perturbations.
* `not_strictAntiOn_comap_decreasingRearrangement_twoPlateauUnit`,
  `exists_perturbation_twoPlateauUnit`: positive and negative intended-domain benchmarks on
  `twoPlateauUnit` over `[0, 1]`.

## Source correspondence

* Section 1, Theorem 1.1 (`arXiv:2607.02348v1`, lines 50--58) —
  `exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero`,
  `exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero`,
  `exists_isLipschitz_real_volume_Icc_levelSet_eq_zero`.
* Section 1, rearrangement consequences (`arXiv:2607.02348v1`, lines 68--69) —
  `exists_isLipschitz_strictAntiOn_comap_decreasingRearrangement`,
  `exists_isLipschitz_strictAntiOn_intervalRearrangement`.
* Section 2, Proof of Theorem 1.1 (`arXiv:2607.02348v1`, lines 175--278) —
  `lipschitzBall`, `isClosed_lipschitzBall`, `largeLevelSetStratum`,
  `isClosed_largeLevelSetStratum`, `interior_preimage_largeLevelSetStratum_eq_empty`,
  `dense_zeroLevelMeasure_in_lipschitzBall`.

## Implementation notes

When `g₀ ∈ X_ε` lies on the boundary `|g₀|_{Lip(I)} = ε` (for example `g₀ = ε • idIccUnit` on
`[0, 1]`, witnessed by `min_div_lipschitzSeminorm_smul_idIccUnit_eq_zero`), the expression
`min (r₀ / (b - a), ε - |g₀|_{Lip(I)})` evaluates to `0`, so Lemma 2.2 (`lam > 0`) cannot be
applied directly. In `interior_preimage_largeLevelSetStratum_eq_empty`, we first radially shrink
`g₀` to `g₁ = (1 - θ) • g₀` with small `θ ∈ (0, 1)` so that `|g₁|_{Lip(I)} < ε` and
`d(g₁, g₀) ≤ r₀ / 4`, and then choose
`λ = min ((r₀ / 3) / (b - a), ε - |g₁|_{Lip(I)}) > 0` so that `d(g₁ + h, g₀) < r₀`. Moreover, on
degenerate intervals `b ≤ a`, every level set in `[a, b]` already has Lebesgue measure `0` with
`g = 0`, so the Theorem 1.1 statements handle all `a, b : ℝ` without restricting to `a < b`.
-/

@[expose] public section

namespace Papers.arxiv_2607_02348

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

private lemma image_coe_setOf_eq_intervalLevelSet {a b : ℝ} (u : C(Set.Icc a b, ℝ)) (y : ℝ) :
    Subtype.val '' {x : Set.Icc a b | u x = y} = intervalLevelSet (⇑u) y := by
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_intervalLevelSet_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, hfz, rfl⟩
    exact ⟨hz, hfz⟩
  · rintro ⟨hxI, hfx⟩
    exact ⟨⟨x, hxI⟩, hfx, rfl⟩

private lemma aemeasurable_of_continuousOn_Icc {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) :
    AEMeasurable u (volume.restrict (Set.Icc a b)) := by
  let u₀ : C(Set.Icc a b, ℝ) :=
    ⟨(Set.Icc a b).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩
  have hmeas : Measurable (Function.extend Subtype.val u₀ 0) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
      u₀.continuous.measurable measurable_const
  refine hmeas.aemeasurable.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
  exact Subtype.coe_injective.extend_apply u₀ 0 ⟨x, hx⟩

section LipschitzBallAndStrata

/-- The closed `ε`-Lipschitz ball `X_ε` inside `C(Set.Icc a b, ℝ)`, consisting of continuous
functions on `[a, b]` that are Lipschitz with `Metric.lipschitzSeminorm ⇑g ≤ ε`. -/
def lipschitzBall (a b ε : ℝ) : Set C(Set.Icc a b, ℝ) :=
  {g : C(Set.Icc a b, ℝ) | Metric.IsLipschitz ⇑g ∧ Metric.lipschitzSeminorm ⇑g ≤ ε}

/-- Explicit equational unfolding of `lipschitzBall`. -/
lemma lipschitzBall_def (a b ε : ℝ) :
    lipschitzBall a b ε =
      {g : C(Set.Icc a b, ℝ) | Metric.IsLipschitz ⇑g ∧ Metric.lipschitzSeminorm ⇑g ≤ ε} :=
  rfl

@[simp, grind =]
lemma mem_lipschitzBall_iff {a b ε : ℝ} {g : C(Set.Icc a b, ℝ)} :
    g ∈ lipschitzBall a b ε ↔ Metric.IsLipschitz ⇑g ∧ Metric.lipschitzSeminorm ⇑g ≤ ε :=
  Iff.rfl

/-- For `0 ≤ ε`, the zero continuous function belongs to `lipschitzBall a b ε`. -/
theorem zero_mem_lipschitzBall {a b ε : ℝ} (hε : 0 ≤ ε) :
    (0 : C(Set.Icc a b, ℝ)) ∈ lipschitzBall a b ε := by
  rw [mem_lipschitzBall_iff]
  refine ⟨Metric.isLipschitz_zero, ?_⟩
  simpa only [ContinuousMap.coe_zero, Metric.lipschitzSeminorm_zero] using hε

/-- The closed `ε`-Lipschitz ball `lipschitzBall a b ε` is a closed subset of
`C(Set.Icc a b, ℝ)` under the supremum metric. -/
theorem isClosed_lipschitzBall (a b ε : ℝ) : IsClosed (lipschitzBall a b ε) := by
  refine isSeqClosed_iff_isClosed.mp fun u g hu htend ↦ ?_
  have hε : 0 ≤ ε :=
    (Metric.lipschitzSeminorm_nonneg ⇑(u 0)).trans (mem_lipschitzBall_iff.mp (hu 0)).2
  have heval : ∀ z : Set.Icc a b, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z ↦
    Metric.tendsto_atTop.mpr fun δ hδ ↦
      (Metric.tendsto_atTop.mp htend δ hδ).imp fun _ hN n hn ↦
        (ContinuousMap.dist_apply_le_dist _).trans_lt (hN n hn)
  have hdist_le : ∀ x y : Set.Icc a b, dist (g x) (g y) ≤ ε * dist x y := by
    intro x y
    have hbound : ∀ n : ℕ, dist (u n x) (u n y) ≤ ε * dist x y := by
      intro n
      rcases mem_lipschitzBall_iff.mp (hu n) with ⟨hnlip, hnle⟩
      exact (Metric.dist_le_lipschitzSeminorm_mul_dist hnlip x y).trans
        (mul_le_mul_of_nonneg_right hnle dist_nonneg)
    exact le_of_tendsto ((heval x).dist (heval y)) (Eventually.of_forall hbound)
  rw [mem_lipschitzBall_iff]
  exact ⟨Metric.isLipschitz_iff_exists_real.mpr ⟨ε, hε, hdist_le⟩,
    Metric.lipschitzSeminorm_le_of_forall hε hdist_le⟩

/-- The `m`-th level-set stratum `F_m` inside `lipschitzBall a b ε`, consisting of Lipschitz
perturbations `g ∈ lipschitzBall a b ε` for which `f + g` has at least one level set in
`Set.Icc a b` of Lebesgue measure at least `1 / m`. -/
def largeLevelSetStratum {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (ε : ℝ) (m : ℕ) :
    Set C(Set.Icc a b, ℝ) :=
  {g ∈ lipschitzBall a b ε | ∃ y : ℝ, (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet (⇑(f + g)) y)}

/-- Explicit equational unfolding of `largeLevelSetStratum`. -/
lemma largeLevelSetStratum_def {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (ε : ℝ) (m : ℕ) :
    largeLevelSetStratum f ε m =
      {g ∈ lipschitzBall a b ε |
        ∃ y : ℝ, (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet (⇑(f + g)) y)} :=
  rfl

@[simp, grind =]
lemma mem_largeLevelSetStratum_iff {a b : ℝ} {f : C(Set.Icc a b, ℝ)} {ε : ℝ} {m : ℕ}
    {g : C(Set.Icc a b, ℝ)} :
    g ∈ largeLevelSetStratum f ε m ↔
      g ∈ lipschitzBall a b ε ∧
        ∃ y : ℝ, (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet (⇑(f + g)) y) :=
  Iff.rfl

/-- Every level-set stratum `largeLevelSetStratum f ε m` is contained in `lipschitzBall a b ε`. -/
theorem largeLevelSetStratum_subset_lipschitzBall {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (ε : ℝ)
    (m : ℕ) : largeLevelSetStratum f ε m ⊆ lipschitzBall a b ε :=
  fun _ hg ↦ (mem_largeLevelSetStratum_iff.mp hg).1

/-- For every positive integer `m > 0`, the level-set stratum `largeLevelSetStratum f ε m` is
closed in `C(Set.Icc a b, ℝ)`. -/
theorem isClosed_largeLevelSetStratum {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (ε : ℝ) {m : ℕ}
    (hm : 0 < m) : IsClosed (largeLevelSetStratum f ε m) := by
  refine isSeqClosed_iff_isClosed.mp fun u g hu htend ↦ ?_
  have hg_ball : g ∈ lipschitzBall a b ε :=
    (isClosed_lipschitzBall a b ε).mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ largeLevelSetStratum_subset_lipschitzBall f ε m (hu n))
  have hm_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / m := by
    rw [one_div, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm)]
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hm))
  choose y hy using fun n ↦ (mem_largeLevelSetStratum_iff.mp (hu n)).2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let M : ℝ := ‖f + g‖ + 1
  have hy_mem : ∀ k : ℕ, y (k + N) ∈ Set.Icc (-M) M := by
    intro k
    have hvol_pos : 0 < volume (intervalLevelSet (⇑(f + u (k + N))) (y (k + N))) :=
      hm_pos.trans_le (hy (k + N))
    have hne : (intervalLevelSet (⇑(f + u (k + N))) (y (k + N))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at hvol_pos
      exact hvol_pos.false
    obtain ⟨x, hx⟩ := hne
    rw [mem_intervalLevelSet_iff] at hx
    rcases hx with ⟨hxI, hfx⟩
    have hdist_u : dist (u (k + N) ⟨x, hxI⟩) (g ⟨x, hxI⟩) < 1 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt (hN (k + N) (Nat.le_add_left N k))
    have hnorm_fg : |(f + g) ⟨x, hxI⟩| ≤ ‖f + g‖ :=
      (f + g).norm_coe_le_norm ⟨x, hxI⟩
    have hdiff : y (k + N) - (f + g) ⟨x, hxI⟩ = u (k + N) ⟨x, hxI⟩ - g ⟨x, hxI⟩ := by
      rw [← hfx]
      simp only [ContinuousMap.add_apply]
      ring
    have habs_diff : |y (k + N) - (f + g) ⟨x, hxI⟩| < 1 := by
      simpa only [hdiff, Real.dist_eq] using hdist_u
    have habs_y : |y (k + N)| ≤ M := by
      calc |y (k + N)|
        _ = |(f + g) ⟨x, hxI⟩ + (y (k + N) - (f + g) ⟨x, hxI⟩)| := by ring_nf
        _ ≤ |(f + g) ⟨x, hxI⟩| + |y (k + N) - (f + g) ⟨x, hxI⟩| := abs_add_le _ _
        _ ≤ ‖f + g‖ + 1 := add_le_add hnorm_fg habs_diff.le
    exact abs_le.mp habs_y
  obtain ⟨y₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hy_mem
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ_tend : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop
  have huψ_tend : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 g) := htend.comp hψ_tend
  let K : ℕ → Set ℝ :=
    fun j ↦ Subtype.val '' {x : Set.Icc a b | |f x + g x - y₀| ≤ 1 / ((j : ℝ) + 1)}
  have hK_anti : Antitone K := by
    intro i j hij x hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one hi_pos (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact hz.trans hdiv
  have hK_compact : ∀ j : ℕ, IsCompact (K j) := by
    intro j
    have hcompact_Icc : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcont : Continuous (fun x : Set.Icc a b ↦ |f x + g x - y₀|) := by fun_prop
    have hclosed : IsClosed {x : Set.Icc a b | |f x + g x - y₀| ≤ 1 / ((j : ℝ) + 1)} :=
      isClosed_Iic.preimage hcont
    exact hclosed.isCompact.image continuous_subtype_val
  have hK_meas : ∀ j : ℕ, NullMeasurableSet (K j) volume :=
    fun j ↦ (hK_compact j).isClosed.measurableSet.nullMeasurableSet
  have hK_fin : ∃ j : ℕ, volume (K j) ≠ ∞ := by
    refine ⟨0, ((measure_mono (t := Set.Icc a b) ?_).trans_lt measure_Icc_lt_top).ne⟩
    rintro x ⟨z, _, rfl⟩
    exact z.2
  have hK_inter : (⋂ j : ℕ, K j) = intervalLevelSet (⇑(f + g)) y₀ := by
    ext x
    simp only [mem_iInter, mem_intervalLevelSet_iff, ContinuousMap.add_apply]
    constructor
    · intro hx
      obtain ⟨z, _, rfl⟩ := hx 0
      refine ⟨z.2, ?_⟩
      have hle : ∀ j : ℕ, |f z + g z - y₀| ≤ 1 / ((j : ℝ) + 1) := by
        intro j
        obtain ⟨w, hw, hw_eq⟩ := hx j
        have hzw : w = z := Subtype.ext hw_eq
        rwa [← hzw]
      have hzero : |f z + g z - y₀| = 0 := by
        refine le_antisymm ?_ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
        have hle_j := hle j
        linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    · rintro ⟨hxI, hfg⟩ j
      refine ⟨⟨x, hxI⟩, ?_, rfl⟩
      simp only [mem_ofPred_eq, hfg, sub_self, abs_zero]
      positivity
  have hK_lb : ∀ j : ℕ, (1 : ℝ≥0∞) / m ≤ volume (K j) := by
    intro j
    have hhalf_pos : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hφ_tend (1 / (2 * ((j : ℝ) + 1))) hhalf_pos
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp huψ_tend (1 / (2 * ((j : ℝ) + 1))) hhalf_pos
    let k : ℕ := max k₁ k₂
    have hy_close : |y (ψ k) - y₀| < 1 / (2 * ((j : ℝ) + 1)) := by
      simpa only [ψ, Function.comp_apply, Real.dist_eq] using hk₁ k (le_max_left k₁ k₂)
    have hu_close : dist (u (ψ k)) g < 1 / (2 * ((j : ℝ) + 1)) := hk₂ k (le_max_right k₁ k₂)
    have hsub : intervalLevelSet (⇑(f + u (ψ k))) (y (ψ k)) ⊆ K j := by
      intro x hx
      rw [mem_intervalLevelSet_iff] at hx
      rcases hx with ⟨hxI, hfx⟩
      refine ⟨⟨x, hxI⟩, ?_, rfl⟩
      simp only [mem_ofPred_eq]
      have hfx' : f ⟨x, hxI⟩ + u (ψ k) ⟨x, hxI⟩ = y (ψ k) := hfx
      have hg_close : |g ⟨x, hxI⟩ - u (ψ k) ⟨x, hxI⟩| < 1 / (2 * ((j : ℝ) + 1)) := by
        rw [← Real.dist_eq, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist _).trans_lt hu_close
      have hsplit : f ⟨x, hxI⟩ + g ⟨x, hxI⟩ - y₀ =
          (g ⟨x, hxI⟩ - u (ψ k) ⟨x, hxI⟩) + (y (ψ k) - y₀) := by
        linarith
      have hsum_eq : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
        have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj_ne]
        ring
      calc |f ⟨x, hxI⟩ + g ⟨x, hxI⟩ - y₀|
        _ ≤ |g ⟨x, hxI⟩ - u (ψ k) ⟨x, hxI⟩| + |y (ψ k) - y₀| := by
          rw [hsplit]
          exact abs_add_le _ _
        _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) :=
          add_le_add hg_close.le hy_close.le
        _ = 1 / ((j : ℝ) + 1) := hsum_eq
    exact (hy (ψ k)).trans (measure_mono hsub)
  have htend_vol : Tendsto (fun j ↦ volume (K j)) atTop (𝓝 (volume (⋂ j : ℕ, K j))) :=
    tendsto_measure_iInter_atTop hK_meas hK_anti hK_fin
  have hge_inter : (1 : ℝ≥0∞) / m ≤ volume (⋂ j : ℕ, K j) :=
    ge_of_tendsto htend_vol (Eventually.of_forall hK_lb)
  rw [hK_inter] at hge_inter
  exact mem_largeLevelSetStratum_iff.mpr ⟨hg_ball, y₀, hge_inter⟩

/-- For a nondegenerate compact interval `Set.Icc a b` (`a < b`) and any `ε > 0`, `m > 0`, the
preimage of `largeLevelSetStratum f ε m` in `lipschitzBall a b ε` has empty interior. -/
theorem interior_preimage_largeLevelSetStratum_eq_empty {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    interior ((Subtype.val : lipschitzBall a b ε → C(Set.Icc a b, ℝ)) ⁻¹'
      largeLevelSetStratum f ε m) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun g₀ hg₀ ↦ ?_
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hg₀
  obtain ⟨r₀, hr₀, hball⟩ := hg₀
  let θ : ℝ := min (1 / 2) ((r₀ / 4) / (‖g₀.1‖ + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_norm : θ * ‖g₀.1‖ ≤ r₀ / 4 := by
    have hle : θ * ‖g₀.1‖ ≤ ((r₀ / 4) / (‖g₀.1‖ + 1)) * ‖g₀.1‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have hfrac : ‖g₀.1‖ / (‖g₀.1‖ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc θ * ‖g₀.1‖
      _ ≤ ((r₀ / 4) / (‖g₀.1‖ + 1)) * ‖g₀.1‖ := hle
      _ = (r₀ / 4) * (‖g₀.1‖ / (‖g₀.1‖ + 1)) := by ring
      _ ≤ (r₀ / 4) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = r₀ / 4 := mul_one _
  let g₁ : C(Set.Icc a b, ℝ) := (1 - θ) • g₀.1
  have hg₀_mem := mem_lipschitzBall_iff.mp g₀.2
  have hg₁_lip : Metric.IsLipschitz ⇑g₁ := by
    simpa only [g₁, ContinuousMap.coe_smul] using hg₀_mem.1.smul (1 - θ)
  have hg₁_semi : Metric.lipschitzSeminorm ⇑g₁ < ε := by
    have h1θ_pos : 0 < 1 - θ := by linarith
    rw [show (⇑g₁ : Set.Icc a b → ℝ) = (1 - θ) • ⇑g₀.1 from rfl, Metric.lipschitzSeminorm_smul,
      abs_of_pos h1θ_pos]
    calc (1 - θ) * Metric.lipschitzSeminorm ⇑g₀.1
      _ ≤ (1 - θ) * ε := mul_le_mul_of_nonneg_left hg₀_mem.2 h1θ_pos.le
      _ < 1 * ε := mul_lt_mul_of_pos_right (by linarith) hε
      _ = ε := one_mul ε
  have hdist_g₁ : dist g₁ g₀.1 ≤ r₀ / 4 := by
    have hsub : g₁ - g₀.1 = (-θ) • g₀.1 := by
      ext x
      simp only [g₁, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ_pos]
    exact hθ_norm
  let lam : ℝ := min ((r₀ / 3) / (b - a)) (ε - Metric.lipschitzSeminorm ⇑g₁)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hlam_pos : 0 < lam := lt_min (div_pos (by positivity) hba_pos) (sub_pos.mpr hg₁_semi)
  let δ : ℝ := (1 : ℝ) / m
  have hδ_pos : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨h, G, _, hh_lip, hh_semi, hh_norm, hG_vol, hlevel⟩ :=
    exists_continuousMap_lipschitz_eq_and_norm_le hab (f + g₁) hlam_pos hδ_pos
  let g : C(Set.Icc a b, ℝ) := g₁ + h
  have hg_lip : Metric.IsLipschitz ⇑g := by
    simpa only [g, ContinuousMap.coe_add] using hg₁_lip.add hh_lip
  have hg_semi : Metric.lipschitzSeminorm ⇑g ≤ ε := by
    calc Metric.lipschitzSeminorm ⇑g
      _ ≤ Metric.lipschitzSeminorm ⇑g₁ + Metric.lipschitzSeminorm ⇑h := by
        simpa only [g, ContinuousMap.coe_add] using Metric.lipschitzSeminorm_add_le hg₁_lip hh_lip
      _ = Metric.lipschitzSeminorm ⇑g₁ + lam := by rw [hh_semi]
      _ ≤ Metric.lipschitzSeminorm ⇑g₁ + (ε - Metric.lipschitzSeminorm ⇑g₁) :=
        add_le_add le_rfl (min_le_right _ _)
      _ = ε := add_sub_cancel _ _
  have hg_ball : g ∈ lipschitzBall a b ε := mem_lipschitzBall_iff.mpr ⟨hg_lip, hg_semi⟩
  have hdist_g : dist (⟨g, hg_ball⟩ : lipschitzBall a b ε) g₀ < r₀ := by
    rw [Subtype.dist_eq]
    have hgh : dist g g₁ ≤ r₀ / 3 := by
      have hsub : g - g₁ = h := by
        ext x
        simp only [g, add_sub_cancel_left]
      rw [dist_eq_norm, hsub]
      calc ‖h‖
        _ ≤ lam * (b - a) := hh_norm
        _ ≤ ((r₀ / 3) / (b - a)) * (b - a) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hba_pos.le
        _ = r₀ / 3 := div_mul_cancel₀ _ hba_pos.ne'
    calc dist g g₀.1
      _ ≤ dist g g₁ + dist g₁ g₀.1 := dist_triangle g g₁ g₀.1
      _ ≤ r₀ / 3 + r₀ / 4 := add_le_add hgh hdist_g₁
      _ < r₀ := by linarith
  have hg_mem_stratum : g ∈ largeLevelSetStratum f ε m := by
    have hmem_pre : (⟨g, hg_ball⟩ : lipschitzBall a b ε) ∈
        (Subtype.val : lipschitzBall a b ε → C(Set.Icc a b, ℝ)) ⁻¹'
          largeLevelSetStratum f ε m :=
      hball hdist_g
    exact hmem_pre
  obtain ⟨y, hy_ge⟩ := (mem_largeLevelSetStratum_iff.mp hg_mem_stratum).2
  have hfg_assoc : f + g = (f + g₁) + h := (add_assoc f g₁ h).symm
  have hsub_G : intervalLevelSet (⇑(f + g)) y ⊆
      (intervalLevelSet (⇑((f + g₁) + h)) y \ G) ∪ G := by
    intro x hx
    rw [hfg_assoc] at hx
    by_cases hxG : x ∈ G
    · exact Or.inr hxG
    · exact Or.inl ⟨hx, hxG⟩
  have hvol_lt : volume (intervalLevelSet (⇑(f + g)) y) < (1 : ℝ≥0∞) / m := by
    have hofReal : ENNReal.ofReal δ = (1 : ℝ≥0∞) / m := by
      dsimp only [δ]
      rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast,
        ← one_div]
    calc volume (intervalLevelSet (⇑(f + g)) y)
      _ ≤ volume ((intervalLevelSet (⇑((f + g₁) + h)) y \ G) ∪ G) := measure_mono hsub_G
      _ ≤ volume (intervalLevelSet (⇑((f + g₁) + h)) y \ G) + volume G := measure_union_le _ _
      _ = 0 + volume G := by rw [hlevel y]
      _ = volume G := zero_add _
      _ < ENNReal.ofReal δ := hG_vol
      _ = (1 : ℝ≥0∞) / m := hofReal
  exact (hy_ge.trans_lt hvol_lt).false

private lemma isLipschitz_idIccUnit : Metric.IsLipschitz ⇑idIccUnit := by
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ ?_⟩
  simp only [idIccUnit_apply, Subtype.dist_eq, Real.dist_eq, one_mul, le_refl]

private lemma lipschitzSeminorm_idIccUnit : Metric.lipschitzSeminorm ⇑idIccUnit = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.lipschitzSeminorm_le_of_forall zero_le_one fun x y ↦ ?_
    simp only [idIccUnit_apply, Subtype.dist_eq, Real.dist_eq, one_mul, le_refl]
  · let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let y₀ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le isLipschitz_idIccUnit
      (x := x₀) (y := y₀) ?_ ?_
    · rw [Subtype.dist_eq, Real.dist_eq]
      norm_num [x₀, y₀]
    · simp only [idIccUnit_apply, Subtype.dist_eq, Real.dist_eq, one_mul, le_refl]

/-- Boundary proof-step witness on `[0, 1]`: for `ε > 0` and `r₀ > 0`, the function
`ε • idIccUnit` lies in `lipschitzBall 0 1 ε` and satisfies
`min (r₀ / (1 - 0)) (ε - Metric.lipschitzSeminorm ⇑(ε • idIccUnit)) = 0`. -/
theorem min_div_lipschitzSeminorm_smul_idIccUnit_eq_zero {ε r₀ : ℝ}
    (hε : 0 < ε) (hr₀ : 0 < r₀) :
    ε • idIccUnit ∈ lipschitzBall 0 1 ε ∧
      min (r₀ / ((1 : ℝ) - 0)) (ε - Metric.lipschitzSeminorm ⇑(ε • idIccUnit)) = 0 := by
  have hsemi : Metric.lipschitzSeminorm ⇑(ε • idIccUnit) = ε := by
    rw [show (⇑(ε • idIccUnit) : Set.Icc (0 : ℝ) 1 → ℝ) = ε • ⇑idIccUnit from rfl,
      Metric.lipschitzSeminorm_smul, abs_of_pos hε, lipschitzSeminorm_idIccUnit, mul_one]
  refine ⟨mem_lipschitzBall_iff.mpr ⟨?_, hsemi.le⟩, ?_⟩
  · simpa only [ContinuousMap.coe_smul] using isLipschitz_idIccUnit.smul ε
  · rw [hsemi, sub_self]
    exact min_eq_right (div_nonneg hr₀.le (by norm_num))

/-- Baire category density theorem: for `a < b`, `f : C(Set.Icc a b, ℝ)`, and `ε > 0`, the set of
perturbations `g ∈ lipschitzBall a b ε` such that every level set of `f + g` has Lebesgue measure
zero is dense in `lipschitzBall a b ε`. -/
theorem dense_zeroLevelMeasure_in_lipschitzBall {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Dense {g : lipschitzBall a b ε | ∀ y : ℝ, volume (intervalLevelSet (⇑(f + g.1)) y) = 0} := by
  have hcomp_Icc : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcomp_C : CompleteSpace C(Set.Icc a b, ℝ) := by
    rw [completeSpace_iff_isComplete_range
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact (Set.Icc a b) ℝ).isUniformInducing,
      (ContinuousMap.equivBoundedOfCompact (Set.Icc a b) ℝ).range_eq_univ]
    exact isComplete_univ
  have hcpm : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (lipschitzBall a b ε) :=
    (isClosed_lipschitzBall a b ε).isCompletelyPseudoMetrizableSpace
  have hbaire : BaireSpace (lipschitzBall a b ε) := inferInstance
  let U : ℕ → Set (lipschitzBall a b ε) :=
    fun n ↦ ((Subtype.val : lipschitzBall a b ε → C(Set.Icc a b, ℝ)) ⁻¹'
      largeLevelSetStratum f ε (n + 1))ᶜ
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    ((isClosed_largeLevelSetStratum f ε
      (Nat.succ_pos n)).preimage continuous_subtype_val).isOpen_compl
  have hU_dense : ∀ n : ℕ, Dense (U n) := fun n ↦
    interior_eq_empty_iff_dense_compl.mp
      (interior_preimage_largeLevelSetStratum_eq_empty hab f hε (Nat.succ_pos n))
  have hdense_iInter : Dense (⋂ n : ℕ, U n) := dense_iInter_of_isOpen_nat hU_open hU_dense
  have heq : (⋂ n : ℕ, U n) =
      {g : lipschitzBall a b ε | ∀ y : ℝ, volume (intervalLevelSet (⇑(f + g.1)) y) = 0} := by
    ext g
    simp only [U, mem_iInter, mem_compl_iff, mem_preimage, mem_largeLevelSetStratum_iff,
      mem_ofPred_eq, not_and, not_exists, not_le]
    constructor
    · intro hg y
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      have hn_pos : 0 < n := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        rw [h0, Nat.cast_zero, ENNReal.inv_zero] at hn
        exact not_top_lt hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hlt := hg k g.2 y
      rw [one_div] at hlt
      exact (hn.trans hlt).false
    · intro hzero n _ y
      rw [hzero y]
      exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top (n + 1))
  rwa [← heq]

end LipschitzBallAndStrata

section MainApproximationTheorems

/-- Bundled `C(Set.Icc a b, ℝ)` formulation of the main approximation theorem: for any `a, b : ℝ`,
`f : C(Set.Icc a b, ℝ)`, and `ε > 0`, there exists `g : C(Set.Icc a b, ℝ)` with
`Metric.IsLipschitz ⇑g`, `Metric.lipschitzSeminorm ⇑g < ε`, and
`∀ y : ℝ, volume (intervalLevelSet (⇑(f + g)) y) = 0`. -/
theorem exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero
    {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Set.Icc a b, ℝ), Metric.IsLipschitz ⇑g ∧
      Metric.lipschitzSeminorm ⇑g < ε ∧
      ∀ y : ℝ, volume (intervalLevelSet (⇑(f + g)) y) = 0 := by
  rcases lt_or_ge a b with hab | hba
  · have hε2 : 0 < ε / 2 := half_pos hε
    have hne : Nonempty (lipschitzBall a b (ε / 2)) := ⟨⟨0, zero_mem_lipschitzBall hε2.le⟩⟩
    obtain ⟨g, hg⟩ := (dense_zeroLevelMeasure_in_lipschitzBall hab f hε2).nonempty
    rcases mem_lipschitzBall_iff.mp g.2 with ⟨hg_lip, hg_le⟩
    exact ⟨g.1, hg_lip, hg_le.trans_lt (half_lt_self hε), hg⟩
  · refine ⟨0, Metric.isLipschitz_zero, ?_, fun y ↦ ?_⟩
    · simpa only [ContinuousMap.coe_zero, Metric.lipschitzSeminorm_zero] using hε
    · have hvol0 : volume (Set.Icc a b) = 0 := by
        rw [Real.volume_Icc, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hba)]
      exact measure_mono_null (intervalLevelSet_subset_Icc (⇑(f + 0)) y) hvol0

/-- Main Lipschitz perturbation approximation theorem: for any `a, b : ℝ`, `f : C(Set.Icc a b, ℝ)`,
and `ε > 0`, there exists a Lipschitz function `g : Set.Icc a b → ℝ` with
`Metric.lipschitzSeminorm g < ε` such that every level set `{x ∈ [a, b] | f x + g x = y}` has
Lebesgue measure zero. -/
theorem exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero
    {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Set.Icc a b → ℝ, Metric.IsLipschitz g ∧
      Metric.lipschitzSeminorm g < ε ∧
      ∀ y : ℝ, volume (intervalLevelSet (fun x ↦ f x + g x) y) = 0 := by
  obtain ⟨g, hg_lip, hg_lt, hg_vol⟩ :=
    exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero f hε
  exact ⟨⇑g, hg_lip, hg_lt, hg_vol⟩

/-- Ambient `ℝ → ℝ` formulation of the main approximation theorem: for any `a, b : ℝ`, any
function `f : ℝ → ℝ` continuous on `Set.Icc a b`, and any `ε > 0`, there exists a globally
Lipschitz function `g : ℝ → ℝ` with `Metric.lipschitzSeminorm g < ε` such that every level set
`{x ∈ Set.Icc a b | f x + g x = y}` has Lebesgue measure zero. -/
theorem exists_isLipschitz_real_volume_Icc_levelSet_eq_zero
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Metric.IsLipschitz g ∧
      Metric.lipschitzSeminorm g < ε ∧
      ∀ y : ℝ, volume {x ∈ Set.Icc a b | f x + g x = y} = 0 := by
  let f₀ : C(Set.Icc a b, ℝ) :=
    ⟨(Set.Icc a b).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g₀, hg₀_lip, hg₀_lt, hg₀_vol⟩ :=
    exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero f₀ hε
  obtain ⟨g, hg_lip, hg_eq, hg_agree⟩ := hg₀_lip.exists_extension_lipschitzSeminorm_eq
  refine ⟨g, hg_lip, hg_eq ▸ hg₀_lt, fun y ↦ ?_⟩
  have heq : {x ∈ Set.Icc a b | f x + g x = y} =
      intervalLevelSet (fun x ↦ f₀ x + g₀ x) y := by
    ext x
    simp only [mem_ofPred_eq, mem_intervalLevelSet_iff]
    constructor
    · rintro ⟨hxI, hxy⟩
      refine ⟨hxI, ?_⟩
      simpa only [f₀, ContinuousMap.coe_mk, domRestrict_apply, hg_agree ⟨x, hxI⟩] using hxy
    · rintro ⟨hxI, hxy⟩
      refine ⟨hxI, ?_⟩
      simpa only [f₀, ContinuousMap.coe_mk, domRestrict_apply, hg_agree ⟨x, hxI⟩] using hxy
  rw [heq]
  exact hg₀_vol y

end MainApproximationTheorems

section RearrangementConsequences

/-- Subspace-measure rearrangement consequence: for `a < b`, `f : C(Set.Icc a b, ℝ)`, and `ε > 0`,
there exists a Lipschitz perturbation `g : C(Set.Icc a b, ℝ)` with `Metric.lipschitzSeminorm ⇑g < ε`
such that the decreasing rearrangement of `f + g` with respect to `Measure.comap Subtype.val volume`
is strictly decreasing on `[0, b - a]`. -/
theorem exists_isLipschitz_strictAntiOn_comap_decreasingRearrangement
    {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Set.Icc a b, ℝ), Metric.IsLipschitz ⇑g ∧
      Metric.lipschitzSeminorm ⇑g < ε ∧
      StrictAntiOn
        ((Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement
          (‖(f + g) ·‖ₑ))
        (Set.Icc 0 (b - a)) := by
  obtain ⟨g, hg_lip, hg_lt, hg_vol⟩ :=
    exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero f hε
  refine ⟨g, hg_lip, hg_lt, ?_⟩
  rw [strictAntiOn_comap_decreasingRearrangement_Icc_iff hab (f + g)]
  intro y
  rw [image_coe_setOf_eq_intervalLevelSet]
  exact hg_vol y

/-- Interval-rearrangement consequence: for `a < b`, `f : ℝ → ℝ` continuous on `Set.Icc a b`, and
`ε > 0`, there exists a globally Lipschitz perturbation `g : ℝ → ℝ` with
`Metric.lipschitzSeminorm g < ε` such that both `intervalRearrangement a b (f + g)` on
`Set.Ioc 0 (b - a)` and `(volume.restrict (Set.Icc a b)).decreasingRearrangement (‖(f + g) ·‖ₑ)` on
`Set.Icc 0 (b - a)` are strictly decreasing. -/
theorem exists_isLipschitz_strictAntiOn_intervalRearrangement
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Metric.IsLipschitz g ∧
      Metric.lipschitzSeminorm g < ε ∧
      StrictAntiOn (intervalRearrangement a b (f + g)) (Set.Ioc 0 (b - a)) ∧
      StrictAntiOn
        ((volume.restrict (Set.Icc a b)).decreasingRearrangement (‖(f + g) ·‖ₑ))
        (Set.Icc 0 (b - a)) := by
  obtain ⟨g, hg_lip, hg_lt, hg_vol⟩ :=
    exists_isLipschitz_real_volume_Icc_levelSet_eq_zero hf hε
  have hae : AEMeasurable (f + g) (volume.restrict (Set.Icc a b)) :=
    aemeasurable_of_continuousOn_Icc (hf.add hg_lip.continuous.continuousOn)
  refine ⟨g, hg_lip, hg_lt, ?_, ?_⟩
  · exact (strictAntiOn_intervalRearrangement_Ioc_iff hab hae).mpr hg_vol
  · exact (strictAntiOn_decreasingRearrangement_Icc_iff hab hae).mpr hg_vol

end RearrangementConsequences

section Benchmarks

/-- Concrete negative witness on `[0, 1]`: the unperturbed two-plateau map `twoPlateauUnit` does
not have a strictly decreasing rearrangement on `[0, 1]`. -/
theorem not_strictAntiOn_comap_decreasingRearrangement_twoPlateauUnit :
    ¬ StrictAntiOn
      ((Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement
        (‖twoPlateauUnit ·‖ₑ))
      (Set.Icc 0 1) := by
  have hiff := strictAntiOn_comap_decreasingRearrangement_Icc_iff zero_lt_one twoPlateauUnit
  rw [sub_zero] at hiff
  rw [hiff]
  push Not
  refine ⟨0, ?_⟩
  rw [image_coe_setOf_eq_intervalLevelSet, volume_intervalLevelSet_twoPlateauUnit_zero]
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

/-- Concrete positive witness on `[0, 1]`: for every `ε > 0`, `twoPlateauUnit` admits a Lipschitz
perturbation `g` with `Metric.lipschitzSeminorm ⇑g < ε` that eliminates all positive-measure level
sets and yields a strictly decreasing rearrangement on `[0, 1]`. -/
theorem exists_perturbation_twoPlateauUnit {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ), Metric.IsLipschitz ⇑g ∧
      Metric.lipschitzSeminorm ⇑g < ε ∧
      positiveLevelValues ⇑(twoPlateauUnit + g) = ∅ ∧
      StrictAntiOn
        ((Measure.comap Subtype.val (volume : Measure ℝ)).decreasingRearrangement
          (‖(twoPlateauUnit + g) ·‖ₑ))
        (Set.Icc 0 1) := by
  obtain ⟨g, hg_lip, hg_lt, hg_vol⟩ :=
    exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero twoPlateauUnit hε
  refine ⟨g, hg_lip, hg_lt, ?_, ?_⟩
  · rw [positiveLevelValues_coe_continuousMap]
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, nonpos_iff_eq_zero]
    exact hg_vol y
  · have hiff :=
      strictAntiOn_comap_decreasingRearrangement_Icc_iff zero_lt_one (twoPlateauUnit + g)
    rw [sub_zero] at hiff
    refine hiff.mpr fun y ↦ ?_
    rw [image_coe_setOf_eq_intervalLevelSet]
    exact hg_vol y

end Benchmarks

end Papers.arxiv_2607_02348
