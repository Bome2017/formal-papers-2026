module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.HalfSpace
public import Papers.arxiv_2608_13374.VoronoiComparison

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Cdf

/-!
# Cube and Centered Lattice Construction for Discrete Lower Bounds

This module formalizes the hypercube/centered-lattice probability measure pair `(μ, ν)` on
`EuclideanSpace ℝ (Fin d)` from Section 4 of Niles-Weed and Shkrob (`arXiv:2608.13374v1`) and
proves Lemma 4.1 (`\label{lem:lattice_props}`) parts (i)–(iii) together with the one-dimensional
CDF / half-space discrepancy representation for part (iv), purely under standard Lean axioms:

1. **Normalized hypercube and centered-grid measures (`cubeUniformMeasure`,
   `gridUniformMeasure`)**: probability measure instances, finite `p`-moments, exact support
   `(gridUniformMeasure d M).support = (centeredGrid d M : Set _)` (finite, countable, nonempty),
   and finiteness of `W_p`, `SW_{p, 1}`, and `voronoiComplexity`.
2. **Open subcube tiling and Voronoi nearest-neighbor coupling (Lemma 4.1(i))**: the measurable
   coordinatewise rounding/clamping map `nearestGridMap d M` pushes `cubeUniformMeasure d` forward
   to `gridUniformMeasure d M` and realizes nearest-neighbor transport almost everywhere, proving
   `VoronoiCondition (cubeUniformMeasure d) (gridUniformMeasure d M)`.
3. **Full `1`-Wasserstein lower bound (Lemma 4.1(ii))**: for `1 ≤ d` and mesh
   `h = 2 / (2 * (M : ℝ) + 1)`, covering the `h / 4`-neighborhood of `centeredGrid d M` by `L^∞`
   boxes shows `W_1(μ, ν) ≥ h / 8`.
4. **Voronoi complexity asymptotics (Lemma 4.1(iii))**: for `2 ≤ d`, Chebyshev-shell summation
   above and an explicit off-grid witness box paired with `[1 / 4, 1 / 2]^d` grid points below
   establish `K_{μ, ν} ≍_d M ^ (d - 1)` across all `1 ≤ M`.
5. **Projected CDF identities and discrepancy bridge (Lemma 4.1(iv) reduction)**: explicit
   formulas for `cdf (θ_# μ)` and `cdf (θ_# ν)` in terms of `halfSpaceCube` and `centeredGrid`,
   giving `SW_{1, 1}(μ, ν) ≤ (2 √d / (2M + 1)^d) * B` from any uniform spherical `L^1` bound.

## Main declarations

- `cubeUniformMeasure`, `gridUniformMeasure`, `support_gridUniformMeasure`,
  `finite_support_gridUniformMeasure`, `countable_support_gridUniformMeasure`,
  `hasFiniteMoment_cubeUniformMeasure`, `hasFiniteMoment_gridUniformMeasure`
- `nearestGridMap`, `map_nearestGridMap_cubeUniformMeasure`,
  `voronoiCondition_cubeUniformMeasure_gridUniformMeasure`
- `ofReal_div_eight_le_wassersteinEDist_cube_grid`,
  `div_eight_le_wassersteinEDist_toReal_cube_grid`
- `voronoiComplexity_cube_grid_ne_top`, `voronoiComplexity_cube_grid_le`,
  `le_voronoiComplexity_cube_grid`, `exists_voronoiComplexity_cube_grid_bounds`,
  `exists_voronoiComplexity_toReal_cube_grid_bounds`
- `cdf_map_euclideanSliceMap_cubeUniformMeasure`,
  `cdf_map_euclideanSliceMap_gridUniformMeasure`,
  `abs_cdf_cubeUniformMeasure_sub_gridUniformMeasure`,
  `sphericalSlicedWassersteinEDist_cube_grid_le_of_discrepancy`,
  `sphericalSlicedWassersteinEDist_toReal_cube_grid_le_of_discrepancy`

## Source correspondence

- `main_ams.tex`, Section 4 (`\label{sec:lb}`),
  `\label{eq:lattice_def}` (`lines 691–696`) and `\label{lem:lattice_props}` (`lines 706–749`).

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter NumberTheory.Discrepancy
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_13374

/-! ### 1. Cube and Grid Uniform Probability Measures -/

section CubeGridMeasures

/-- The normalized Lebesgue probability measure `μ = Unif([-1, 1]^d)` on `centeredCube d`. -/
def cubeUniformMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (centeredCube d))⁻¹ • volume.restrict (centeredCube d)

/-- Definitional equation for `cubeUniformMeasure`. -/
theorem cubeUniformMeasure_def (d : ℕ) :
    cubeUniformMeasure d = (volume (centeredCube d))⁻¹ • volume.restrict (centeredCube d) := by
  rw [cubeUniformMeasure]

/-- Evaluation formula for `cubeUniformMeasure d` on any set `s`. -/
theorem cubeUniformMeasure_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    cubeUniformMeasure d s = ((2 : ℝ≥0∞) ^ d)⁻¹ * volume (s ∩ centeredCube d) := by
  rw [cubeUniformMeasure_def, smul_apply, smul_eq_mul, volume_centeredCube,
    Measure.restrict_apply' (measurableSet_centeredCube d)]

/-- `cubeUniformMeasure d` is a probability measure in every dimension `d`. -/
instance instIsProbabilityMeasureCubeUniformMeasure (d : ℕ) :
    IsProbabilityMeasure (cubeUniformMeasure d) where
  measure_univ := by
    rw [cubeUniformMeasure_apply, Set.univ_inter, volume_centeredCube]
    exact ENNReal.inv_mul_cancel (pow_ne_zero d (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Almost every point under `cubeUniformMeasure d` belongs to `centeredCube d`. -/
theorem ae_mem_centeredCube_cubeUniformMeasure (d : ℕ) :
    ∀ᵐ x ∂cubeUniformMeasure d, x ∈ centeredCube d := by
  rw [ae_iff,
    show {x : EuclideanSpace ℝ (Fin d) | x ∉ centeredCube d} = (centeredCube d)ᶜ from rfl,
    cubeUniformMeasure_apply, Set.compl_inter_self, measure_empty, mul_zero]

/-- `cubeUniformMeasure d` has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_cubeUniformMeasure (p : ℝ≥0∞) (d : ℕ) :
    TauCeti.HasFiniteMoment p (cubeUniformMeasure d) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isCompact_centeredCube d).isBounded
    (ae_mem_centeredCube_cubeUniformMeasure d)

/-- The uniform empirical probability measure `ν = N⁻¹ ∑_{y ∈ Λ_M} δ_y` on `centeredGrid d M`. -/
def gridUniformMeasure (d M : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (((centeredGrid d M).card : ℝ≥0∞))⁻¹ • ∑ y ∈ centeredGrid d M, Measure.dirac y

/-- Definitional equation for `gridUniformMeasure`. -/
theorem gridUniformMeasure_def (d M : ℕ) :
    gridUniformMeasure d M =
      (((centeredGrid d M).card : ℝ≥0∞))⁻¹ • ∑ y ∈ centeredGrid d M, Measure.dirac y := by
  rw [gridUniformMeasure]

/-- Evaluation formula for `gridUniformMeasure d M` on measurable sets via indicator sums. -/
theorem gridUniformMeasure_apply {d M : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    gridUniformMeasure d M s =
      ((((2 * M + 1) ^ d : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ y ∈ centeredGrid d M, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  rw [gridUniformMeasure_def, smul_apply, smul_eq_mul, card_centeredGrid, FunLike.coe_sum,
    Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ Measure.dirac_apply' y hs)

/-- `gridUniformMeasure d M` is a probability measure for all `d M : ℕ`. -/
instance instIsProbabilityMeasureGridUniformMeasure (d M : ℕ) :
    IsProbabilityMeasure (gridUniformMeasure d M) where
  measure_univ := by
    have hpos : (((2 * M + 1) ^ d : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast pow_ne_zero d (by omega : 2 * M + 1 ≠ 0)
    rw [gridUniformMeasure_apply MeasurableSet.univ]
    simp only [Set.indicator_univ, Finset.sum_const, card_centeredGrid, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

/-- The complement of `centeredGrid d M` has measure zero under `gridUniformMeasure d M`. -/
theorem gridUniformMeasure_compl_centeredGrid (d M : ℕ) :
    gridUniformMeasure d M (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  rw [gridUniformMeasure_apply (centeredGrid d M).finite_toSet.isClosed.measurableSet.compl]
  have hzero : ∑ y ∈ centeredGrid d M,
      (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _
  rw [hzero, mul_zero]

/-- Almost every point under `gridUniformMeasure d M` belongs to `centeredGrid d M`. -/
theorem ae_mem_centeredGrid_gridUniformMeasure (d M : ℕ) :
    ∀ᵐ y ∂gridUniformMeasure d M, y ∈ centeredGrid d M :=
  ae_iff.mpr (gridUniformMeasure_compl_centeredGrid d M)

/-- `gridUniformMeasure d M` has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_gridUniformMeasure (p : ℝ≥0∞) (d M : ℕ) :
    TauCeti.HasFiniteMoment p (gridUniformMeasure d M) :=
  TauCeti.hasFiniteMoment_of_ae_mem_finset 0 (ae_mem_centeredGrid_gridUniformMeasure d M)

/-- The topological support of `gridUniformMeasure d M` is `(centeredGrid d M : Set _)`. -/
@[simp]
theorem support_gridUniformMeasure (d M : ℕ) :
    (gridUniformMeasure d M).support = (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed (centeredGrid d M).finite_toSet.isClosed
      (mem_ae_iff.mpr (gridUniformMeasure_compl_centeredGrid d M))) fun y hy ↦ ?_
  rw [Measure.support_eq_forall_isOpen]
  intro u hyu hu
  rw [gridUniformMeasure_apply hu.measurableSet]
  have h1 : (1 : ℝ≥0∞) ≤ ∑ z ∈ centeredGrid d M, u.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    simpa [Set.indicator_of_mem hyu] using
      Finset.single_le_sum (f := fun z ↦ u.indicator (fun _ ↦ (1 : ℝ≥0∞)) z)
        (fun _ _ ↦ zero_le) hy
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
    (zero_lt_one.trans_le h1).ne'

/-- `(gridUniformMeasure d M).support` is finite. -/
theorem finite_support_gridUniformMeasure (d M : ℕ) :
    (gridUniformMeasure d M).support.Finite := by
  rw [support_gridUniformMeasure]; exact (centeredGrid d M).finite_toSet

/-- `(gridUniformMeasure d M).support` is countable. -/
theorem countable_support_gridUniformMeasure (d M : ℕ) :
    (gridUniformMeasure d M).support.Countable :=
  (finite_support_gridUniformMeasure d M).countable

/-- `(gridUniformMeasure d M).support` is nonempty. -/
theorem nonempty_support_gridUniformMeasure (d M : ℕ) :
    (gridUniformMeasure d M).support.Nonempty := by
  rw [support_gridUniformMeasure]; exact Finset.coe_nonempty.mpr (centeredGrid_nonempty d M)

/-- Finiteness of `TauCeti.wassersteinEDist p (cubeUniformMeasure d) (gridUniformMeasure d M)`. -/
theorem wassersteinEDist_cube_grid_ne_top (p : ℝ≥0∞) (d M : ℕ) :
    TauCeti.wassersteinEDist p (cubeUniformMeasure d) (gridUniformMeasure d M) ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_cubeUniformMeasure p d)).mp (hasFiniteMoment_gridUniformMeasure p d M)

/-- Finiteness of
`MeasureTheory.sphericalSlicedWassersteinEDist p (cubeUniformMeasure d) (gridUniformMeasure d M)`
for `1 ≤ d`. -/
theorem sphericalSlicedWassersteinEDist_cube_grid_ne_top {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (M : ℕ) :
    sphericalSlicedWassersteinEDist p (cubeUniformMeasure d) (gridUniformMeasure d M) ≠ ∞ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact ne_top_of_le_ne_top (wassersteinEDist_cube_grid_ne_top p d M)
    (sphericalSlicedWassersteinEDist_le_wassersteinEDist p _ _)

/-- Finiteness of `voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M)`. -/
theorem voronoiComplexity_cube_grid_ne_top (d M : ℕ) :
    voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_
    (voronoiComplexity_le_encard (cubeUniformMeasure d) (nonempty_support_gridUniformMeasure d M))
  rw [support_gridUniformMeasure]
  exact ENat.toENNReal_ne_top.mpr (centeredGrid d M).finite_toSet.encard_lt_top.ne

end CubeGridMeasures

/-! ### 2. Open Subcube Tiling and Lemma 4.1(i) (`VoronoiCondition`) -/

section SubcubeTilingAndVoronoi

private abbrev gridIndexSet (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M

private lemma card_gridIndexSet (d M : ℕ) : (gridIndexSet d M).card = (2 * M + 1) ^ d := by
  rw [Fintype.card_piFinset_const, Int.card_Icc,
    show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega]

private lemma centeredGridPt_mem_centeredGrid {d M : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ gridIndexSet d M) : centeredGridPt d M j ∈ centeredGrid d M := by
  rw [centeredGrid_def]; exact Finset.mem_image_of_mem _ hj

private lemma volume_box_Icc {d : ℕ} (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  have hS_closed : IsClosed S := by
    have heq : S =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (a i) (b i) := by
      ext x; simp [S]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e.symm ⁻¹' S = Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, S, e]; rfl
  rw [← hmp.symm.measure_preimage hS_closed.measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  simp only [Real.volume_Icc]

private def openSubcube (d M : ℕ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (centeredGridPt d M j i - (2 / (2 * (M : ℝ) + 1)) / 2)
    (centeredGridPt d M j i + (2 / (2 * (M : ℝ) + 1)) / 2)}

private lemma measurableSet_openSubcube (d M : ℕ) (j : Fin d → ℤ) :
    MeasurableSet (openSubcube d M j) := by
  have heq : openSubcube d M j = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Ioo (centeredGridPt d M j i - (2 / (2 * (M : ℝ) + 1)) / 2)
        (centeredGridPt d M j i + (2 / (2 * (M : ℝ) + 1)) / 2) := by ext x; simp [openSubcube]
  exact (heq ▸ isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma openSubcube_subset_centeredCube {d M : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ gridIndexSet d M) : openSubcube d M j ⊆ centeredCube d := by
  intro x hx
  refine mem_centeredCube_iff.mpr fun i ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hj) i)
  have h1R : -(M : ℝ) ≤ (j i : ℝ) := by exact_mod_cast h1
  have h2R : (j i : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  obtain ⟨hx1, hx2⟩ := hx i
  simp only [centeredGridPt_apply] at hx1 hx2
  have hlb : -1 ≤ (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ) - (2 / (2 * (M : ℝ) + 1)) / 2 := by
    rw [show (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ) - (2 / (2 * (M : ℝ) + 1)) / 2 =
      (2 * (j i : ℝ) - 1) / (2 * (M : ℝ) + 1) by ring, le_div_iff₀ hden]; linarith
  have hub : (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ) + (2 / (2 * (M : ℝ) + 1)) / 2 ≤ 1 := by
    rw [show (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ) + (2 / (2 * (M : ℝ) + 1)) / 2 =
      (2 * (j i : ℝ) + 1) / (2 * (M : ℝ) + 1) by ring, div_le_iff₀ hden]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_openSubcube {d M : ℕ} {j₁ j₂ : Fin d → ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (openSubcube d M j₁) (openSubcube d M j₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ : ∃ i : Fin d, j₁ i ≠ j₂ i := by
    by_contra! hall; exact hne (funext hall)
  have hh : (0 : ℝ) < 2 / (2 * (M : ℝ) + 1) := by positivity
  obtain ⟨ha₁, hb₁⟩ := hx₁ i; obtain ⟨ha₂, hb₂⟩ := hx₂ i
  simp only [centeredGridPt_apply] at ha₁ hb₁ ha₂ hb₂
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hleR : (j₁ i : ℝ) + 1 ≤ (j₂ i : ℝ) := by exact_mod_cast (by omega : j₁ i + 1 ≤ j₂ i)
    linarith [show (2 / (2 * (M : ℝ) + 1)) * (j₁ i : ℝ) + (2 / (2 * (M : ℝ) + 1)) / 2 ≤
      (2 / (2 * (M : ℝ) + 1)) * (j₂ i : ℝ) - (2 / (2 * (M : ℝ) + 1)) / 2 by nlinarith]
  · have hleR : (j₂ i : ℝ) + 1 ≤ (j₁ i : ℝ) := by exact_mod_cast (by omega : j₂ i + 1 ≤ j₁ i)
    linarith [show (2 / (2 * (M : ℝ) + 1)) * (j₂ i : ℝ) + (2 / (2 * (M : ℝ) + 1)) / 2 ≤
      (2 / (2 * (M : ℝ) + 1)) * (j₁ i : ℝ) - (2 / (2 * (M : ℝ) + 1)) / 2 by nlinarith]

private lemma cubeUniformMeasure_openSubcube {d M : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ gridIndexSet d M) :
    cubeUniformMeasure d (openSubcube d M j) = ((((2 * M + 1) ^ d : ℕ) : ℝ≥0∞))⁻¹ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e.symm ⁻¹' openSubcube d M j = Set.pi Set.univ fun i : Fin d ↦
      Set.Ioo (centeredGridPt d M j i - (2 / (2 * (M : ℝ) + 1)) / 2)
        (centeredGridPt d M j i + (2 / (2 * (M : ℝ) + 1)) / 2) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, openSubcube, e]; rfl
  have hvol : volume (openSubcube d M j) = ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) ^ d) := by
    rw [← hmp.symm.measure_preimage (measurableSet_openSubcube d M j).nullMeasurableSet, hpre,
      volume_pi_pi]
    have hsub (i : Fin d) :
        (centeredGridPt d M j i + (2 / (2 * (M : ℝ) + 1)) / 2) -
          (centeredGridPt d M j i - (2 / (2 * (M : ℝ) + 1)) / 2) =
          2 / (2 * (M : ℝ) + 1) := by ring
    simp only [Real.volume_Ioo, hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / (2 * (M : ℝ) + 1))]
  rw [cubeUniformMeasure_apply, Set.inter_eq_self_of_subset_left
    (openSubcube_subset_centeredCube hj), hvol]
  have hrew : (2 / (2 * (M : ℝ) + 1)) ^ d = (2 : ℝ) ^ d * ((((2 * M + 1) ^ d : ℕ) : ℝ))⁻¹ := by
    rw [div_pow, div_eq_mul_inv]; push_cast; rfl
  rw [hrew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
    ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero d (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
    one_mul]

private lemma ae_mem_biUnion_openSubcube (d M : ℕ) :
    ∀ᵐ x ∂cubeUniformMeasure d, x ∈ ⋃ j ∈ gridIndexSet d M, openSubcube d M j := by
  have hm : MeasurableSet (⋃ j ∈ gridIndexSet d M, openSubcube d M j) :=
    Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_openSubcube d M j
  have hprob : cubeUniformMeasure d (⋃ j ∈ gridIndexSet d M, openSubcube d M j) = 1 := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_openSubcube hne)
      (fun j _ ↦ measurableSet_openSubcube d M j),
      Finset.sum_congr rfl fun _ hj ↦ cubeUniformMeasure_openSubcube hj,
      Finset.sum_const, card_gridIndexSet, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast pow_ne_zero d (by omega : 2 * M + 1 ≠ 0))
      (ENNReal.natCast_ne_top _)
  rw [ae_iff, show {x | x ∉ ⋃ j ∈ gridIndexSet d M, openSubcube d M j} =
    (⋃ j ∈ gridIndexSet d M, openSubcube d M j)ᶜ from rfl, prob_compl_eq_one_sub hm, hprob,
    tsub_self]

private lemma dist_centeredGridPt_eq_infDist_of_mem_openSubcube {d M : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ gridIndexSet d M) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openSubcube d M j) :
    dist x (centeredGridPt d M j) =
      Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) := by
  have hy_mem : centeredGridPt d M j ∈ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.mem_coe.mpr (centeredGridPt_mem_centeredGrid hj)
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hy_mem)
  refine (Metric.le_infDist (Finset.coe_nonempty.mpr (centeredGrid_nonempty d M))).mpr
    fun y hy ↦ ?_
  rcases mem_centeredGrid_iff.mp hy with ⟨j', -, rfl⟩
  have hh : (0 : ℝ) < 2 / (2 * (M : ℝ) + 1) := by positivity
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq, sq_le_sq, abs_abs, abs_abs]
  by_cases hij : j' i = j i
  · rw [centeredGridPt_apply, centeredGridPt_apply, hij]
  · obtain ⟨hx1, hx2⟩ := hx i
    have habs_lt : |x i - centeredGridPt d M j i| < (2 / (2 * (M : ℝ) + 1)) / 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint_ge : (1 : ℝ) ≤ |(j' i : ℝ) - (j i : ℝ)| := by
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_one] using
        (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs (sub_ne_zero.mpr hij))
    have hgrid_sep : 2 / (2 * (M : ℝ) + 1) ≤
        |centeredGridPt d M j' i - centeredGridPt d M j i| := by
      rw [centeredGridPt_apply, centeredGridPt_apply, ← mul_sub, abs_mul, abs_of_pos hh]
      nlinarith
    have htri : |centeredGridPt d M j' i - centeredGridPt d M j i| ≤
        |x i - centeredGridPt d M j i| + |x i - centeredGridPt d M j' i| := by
      simpa only [sub_sub_sub_cancel_left] using
        abs_sub (x i - centeredGridPt d M j i) (x i - centeredGridPt d M j' i)
    linarith

private def nearestCoordIdx (M : ℕ) (t : ℝ) : ℤ :=
  max (-(M : ℤ)) (min (M : ℤ) ⌊t / (2 / (2 * (M : ℝ) + 1)) + 1 / 2⌋)

private lemma measurable_nearestCoordIdx (M : ℕ) : Measurable (nearestCoordIdx M) := by
  have hm_aff : Measurable fun t : ℝ ↦ t / (2 / (2 * (M : ℝ) + 1)) + 1 / 2 := by fun_prop
  have hm_clamp : Measurable fun k : ℤ ↦ max (-(M : ℤ)) (min (M : ℤ) k) :=
    Measurable.of_discrete
  exact hm_clamp.comp (Int.measurable_floor.comp hm_aff)

private lemma nearestCoordIdx_mem_Icc (M : ℕ) (t : ℝ) :
    nearestCoordIdx M t ∈ Finset.Icc (-(M : ℤ)) M :=
  Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

private lemma nearestCoordIdx_eq_of_mem_Ioo {M : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (-(M : ℤ)) M)
    {t : ℝ} (ht : t ∈ Set.Ioo ((2 / (2 * (M : ℝ) + 1)) * (k : ℝ) - (2 / (2 * (M : ℝ) + 1)) / 2)
      ((2 / (2 * (M : ℝ) + 1)) * (k : ℝ) + (2 / (2 * (M : ℝ) + 1)) / 2)) :
    nearestCoordIdx M t = k := by
  have hh : (0 : ℝ) < 2 / (2 * (M : ℝ) + 1) := by positivity
  obtain ⟨ht1, ht2⟩ := ht
  have hfloor : ⌊t / (2 / (2 * (M : ℝ) + 1)) + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨by linarith [(lt_div_iff₀ hh).mpr (by linarith :
        ((k : ℝ) - 1 / 2) * (2 / (2 * (M : ℝ) + 1)) < t)],
      by linarith [(div_lt_iff₀ hh).mpr (by linarith :
        t < ((k : ℝ) + 1 / 2) * (2 / (2 * (M : ℝ) + 1)))]⟩
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rw [nearestCoordIdx, hfloor, min_eq_right hk2, max_eq_right hk1]

/-- Coordinatewise rounding/clamping map sending each `x : EuclideanSpace ℝ (Fin d)` to a point of
`centeredGrid d M`, agreeing with `centeredGridPt d M j` on every `openSubcube d M j`
(`j ∈ {-M, ..., M}^d`). -/
def nearestGridMap (d M : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  centeredGridPt d M (fun i ↦ nearestCoordIdx M (x i))

/-- Definitional equation for `nearestGridMap`. -/
theorem nearestGridMap_def (d M : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    nearestGridMap d M x =
      centeredGridPt d M (fun i ↦ max (-(M : ℤ))
        (min (M : ℤ) ⌊x i / (2 / (2 * (M : ℝ) + 1)) + 1 / 2⌋)) := by
  simp only [nearestGridMap, nearestCoordIdx]

/-- Borel measurability of `nearestGridMap d M`. -/
theorem measurable_nearestGridMap (d M : ℕ) : Measurable (nearestGridMap d M) :=
  Measurable.of_discrete.comp <| measurable_pi_iff.mpr fun i ↦
    (measurable_nearestCoordIdx M).comp (PiLp.continuous_apply 2 _ i).measurable

private lemma nearestGridMap_eq_of_mem_openSubcube {d M : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ gridIndexSet d M) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openSubcube d M j) :
    nearestGridMap d M x = centeredGridPt d M j := by
  rw [nearestGridMap]; congr 1; funext i
  have hxi := hx i; rw [centeredGridPt_apply] at hxi
  exact nearestCoordIdx_eq_of_mem_Ioo ((Fintype.mem_piFinset.mp hj) i) hxi

/-- Pushing `cubeUniformMeasure d` forward along `nearestGridMap d M` produces
`gridUniformMeasure d M`. -/
theorem map_nearestGridMap_cubeUniformMeasure (d M : ℕ) :
    (cubeUniformMeasure d).map (nearestGridMap d M) = gridUniformMeasure d M := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_nearestGridMap d M) hs]
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ gridIndexSet d M, openSubcube d M j
  have hU_compl : cubeUniformMeasure d Uᶜ = 0 := ae_iff.mp (ae_mem_biUnion_openSubcube d M)
  let s' : Set (EuclideanSpace ℝ (Fin d)) := nearestGridMap d M ⁻¹' s
  have hinter : cubeUniformMeasure d s' = cubeUniformMeasure d (s' ∩ U) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : s' ⊆ (s' ∩ U) ∪ Uᶜ := fun x hx ↦
      (em (x ∈ U)).imp (fun hxU ↦ ⟨hx, hxU⟩) id
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hU_compl]))
  have hbiUnion : s' ∩ U = ⋃ j ∈ gridIndexSet d M, s' ∩ openSubcube d M j := by
    ext x; simp [U, Set.mem_iUnion]
  rw [hinter, hbiUnion,
    measure_biUnion_finset (fun _ _ _ _ hne ↦
      (disjoint_openSubcube hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun j _ ↦ (measurable_nearestGridMap d M hs).inter (measurableSet_openSubcube d M j)),
    gridUniformMeasure_apply hs, sum_centeredGrid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hjs : centeredGridPt d M j ∈ s
  · have hset : s' ∩ openSubcube d M j = openSubcube d M j :=
      Set.inter_eq_right.mpr fun x hx ↦ by
        change nearestGridMap d M x ∈ s
        rwa [nearestGridMap_eq_of_mem_openSubcube hj hx]
    rw [hset, cubeUniformMeasure_openSubcube hj, Set.indicator_of_mem hjs, mul_one]
  · have hset : s' ∩ openSubcube d M j = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hx⟩ ↦ by
        change nearestGridMap d M x ∈ s at hxs
        rw [nearestGridMap_eq_of_mem_openSubcube hj hx] at hxs
        exact hjs hxs
    rw [hset, measure_empty, Set.indicator_of_notMem hjs, mul_zero]

/-- `VoronoiCondition` holds for `(cubeUniformMeasure d, gridUniformMeasure d M)`. -/
theorem voronoiCondition_cubeUniformMeasure_gridUniformMeasure (d M : ℕ) :
    VoronoiCondition (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  rw [voronoiCondition_def]
  have hm : Measurable (nearestGridMap d M) := measurable_nearestGridMap d M
  let γ := TauCeti.graphPlan (nearestGridMap d M) (cubeUniformMeasure d)
  have hγ : TauCeti.IsCoupling γ (cubeUniformMeasure d) (gridUniformMeasure d M) := by
    rw [← map_nearestGridMap_cubeUniformMeasure d M]
    exact TauCeti.isCoupling_graphPlan_map hm.aemeasurable
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [TauCeti.ae_snd_eq_graphPlan hm.aemeasurable,
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_biUnion_openSubcube d M)]
    with p hp2 hp1
  rcases Set.mem_iUnion₂.mp hp1 with ⟨j, hj, hxp⟩
  rw [hp2, nearestGridMap_eq_of_mem_openSubcube hj hxp, support_gridUniformMeasure]
  exact dist_centeredGridPt_eq_infDist_of_mem_openSubcube hj hxp

end SubcubeTilingAndVoronoi

/-! ### 3. Full `1`-Wasserstein Lower Bound -/

section WassersteinLowerBound

/-- **Extended-real `W_1` lower bound for the hypercube and centered grid.** For `1 ≤ d` and
`M : ℕ`, with mesh `h = 2 / (2 * (M : ℝ) + 1)`,
`ENNReal.ofReal (h / 8) ≤ TauCeti.wassersteinEDist 1 (cubeUniformMeasure d)
  (gridUniformMeasure d M)`. -/
theorem ofReal_div_eight_le_wassersteinEDist_cube_grid {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) / 8) ≤
      TauCeti.wassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  set h : ℝ := 2 / (2 * (M : ℝ) + 1)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hW_eq : TauCeti.wassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) =
      ∫⁻ x, Metric.infEDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))
        ∂cubeUniformMeasure d := by
    simpa only [ENNReal.toReal_one, ENNReal.rpow_one, support_gridUniformMeasure] using
      wassersteinEDist_rpow_eq_lintegral_infEDist (p := 1) le_rfl ENNReal.one_ne_top
        (cubeUniformMeasure d) (gridUniformMeasure d M)
        (voronoiCondition_cubeUniformMeasure_gridUniformMeasure d M)
  rw [hW_eq]
  let S_lt : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | Metric.infEDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) <
      ENNReal.ofReal (h / 4)}
  have hm_S : MeasurableSet S_lt :=
    measurableSet_lt Metric.continuous_infEDist.measurable measurable_const
  let B (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i, x i ∈ Set.Icc (y i - h / 4) (y i + h / 4)}
  have hsub : S_lt ⊆ ⋃ y ∈ centeredGrid d M, B y := fun x hx ↦ by
    obtain ⟨y, hy, hed⟩ := Metric.infEDist_lt_iff.mp hx
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hed
    refine Set.mem_iUnion₂.mpr ⟨y, hy, fun i ↦ ?_⟩
    have hcoord : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    exact ⟨by linarith [(abs_le.mp (hcoord.trans hed.le)).1],
      by linarith [(abs_le.mp (hcoord.trans hed.le)).2]⟩
  have hB_meas (y : EuclideanSpace ℝ (Fin d)) :
      cubeUniformMeasure d (B y) ≤ ENNReal.ofReal ((h / 4) ^ d) := by
    rw [cubeUniformMeasure_apply]
    have hvol_B : volume (B y) = ENNReal.ofReal ((h / 2) ^ d) := by
      rw [volume_box_Icc]
      have hdiff (i : Fin d) : (y i + h / 4) - (y i - h / 4) = h / 2 := by ring
      simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity : 0 ≤ h / 2)]
    refine (mul_le_mul_right (measure_mono Set.inter_subset_left) _).trans_eq ?_
    have h2inv : ((2 : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    rw [hvol_B, h2inv, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [inv_mul_eq_div, ← div_pow]; ring_nf
  have hS_le : cubeUniformMeasure d S_lt ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun y _ ↦ hB_meas y).trans ?_
    rw [Finset.sum_const, card_centeredGrid, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hprod : ((((2 * M + 1) ^ d : ℕ) : ℝ) * (h / 4) ^ d) = (1 / 2 : ℝ) ^ d := by
      have hcast : (((2 * M + 1) ^ d : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ d := by push_cast; rfl
      have hbase : (2 * (M : ℝ) + 1) * (h / 4) = 1 / 2 := by
        dsimp [h]; have : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hcast, ← mul_pow, hbase]
    have hpow_le : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hd
    refine (ENNReal.ofReal_le_ofReal (hprod ▸ hpow_le)).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hcompl_ge : (2 : ℝ≥0∞)⁻¹ ≤ cubeUniformMeasure d S_ltᶜ := by
    rw [prob_compl_eq_one_sub hm_S]
    refine le_of_eq_of_le ?_ (tsub_le_tsub_left hS_le 1)
    rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
  calc ENNReal.ofReal (h / 8)
      = ENNReal.ofReal (h / 4) * (2 : ℝ≥0∞)⁻¹ := by
          rw [show h / 8 = (h / 4) * (2 : ℝ)⁻¹ by ring, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (h / 4) * cubeUniformMeasure d S_ltᶜ := mul_le_mul_right hcompl_ge _
    _ = ∫⁻ _ in S_ltᶜ, ENNReal.ofReal (h / 4) ∂cubeUniformMeasure d :=
          (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S_ltᶜ, Metric.infEDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))
          ∂cubeUniformMeasure d := setLIntegral_mono' hm_S.compl fun _ hx ↦ not_lt.mp hx
    _ ≤ ∫⁻ x, Metric.infEDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))
          ∂cubeUniformMeasure d := setLIntegral_le_lintegral _ _

/-- Real-valued (`toReal`) form of `ofReal_div_eight_le_wassersteinEDist_cube_grid` (`1 ≤ d`). -/
theorem div_eight_le_wassersteinEDist_toReal_cube_grid {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (2 / (2 * (M : ℝ) + 1)) / 8 ≤
      (TauCeti.wassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal := by
  have htr := ENNReal.toReal_mono (wassersteinEDist_cube_grid_ne_top 1 d M)
    (ofReal_div_eight_le_wassersteinEDist_cube_grid hd M)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

end WassersteinLowerBound

/-! ### 4. Lemma 4.1(iii): Voronoi Complexity Asymptotics -/

section VoronoiComplexityAsymptotics

private lemma cubeUniformMeasure_compl_centeredGrid_ne_zero {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    cubeUniformMeasure d (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ ≠ 0 := by
  have hsing (y : EuclideanSpace ℝ (Fin d)) :
      volume ({y} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    have heq : ({y} : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ i, x i ∈ Set.Icc (y i) (y i)} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.Icc_self, Set.mem_singleton_iff]
      exact ⟨fun h i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h,
        fun h ↦ by ext i; exact h i⟩
    rw [heq, volume_box_Icc]
    simp only [sub_self, ENNReal.ofReal_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact zero_pow (by omega)
  have hvol_grid : volume (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    have hsub : (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ⋃ y ∈ centeredGrid d M, ({y} : Set (EuclideanSpace ℝ (Fin d))) :=
      fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, rfl⟩
    exact le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (by simp [hsing]))) bot_le
  have hgrid_zero :
      cubeUniformMeasure d (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [cubeUniformMeasure_apply, nonpos_iff_eq_zero.mp
      ((measure_mono Set.inter_subset_left).trans_eq hvol_grid), mul_zero]
  rw [prob_compl_eq_one_sub (centeredGrid d M).finite_toSet.isClosed.measurableSet, hgrid_zero,
    tsub_zero]
  exact one_ne_zero

private lemma voronoiComplexityAt_one_centeredGrid_eq_ofReal {d M : ℕ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))) :
    voronoiComplexityAt 1 (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) x =
      ENNReal.ofReal
        (Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) *
          ∑ y ∈ centeredGrid d M, (dist x y)⁻¹) := by
  rw [voronoiComplexityAt_def]
  simp only [Nat.cast_one, div_one, ENNReal.rpow_one, pow_one]
  have hinf : Metric.infEDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top
      (Finset.coe_nonempty.mpr (centeredGrid_nonempty d M)))).symm
  have hsum : (∑' y : (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))),
        (edist x (y : EuclideanSpace ℝ (Fin d)))⁻¹) =
      ENNReal.ofReal (∑ y ∈ centeredGrid d M, (dist x y)⁻¹) := by
    refine (Finset.tsum_subtype (centeredGrid d M) (fun z ↦ (edist x z)⁻¹)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ inv_nonneg.mpr dist_nonneg)]
    exact Finset.sum_congr rfl fun y hy ↦ by
      have hxy : x ≠ y := fun h ↦ hx (h ▸ Finset.mem_coe.mpr hy)
      rw [edist_dist, ENNReal.ofReal_inv_of_pos (dist_pos.mpr hxy)]
  rw [hinf, hsum, ← ENNReal.ofReal_mul Metric.infDist_nonneg]

private lemma abs_sub_nearestCoordIdx_le_half {M : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |t - (2 / (2 * (M : ℝ) + 1)) * (nearestCoordIdx M t : ℝ)| ≤
      (2 / (2 * (M : ℝ) + 1)) / 2 := by
  set h : ℝ := 2 / (2 * (M : ℝ) + 1)
  have hh : 0 < h := by dsimp [h]; positivity
  have h1_eq : h * ((M : ℝ) + 1 / 2) = 1 := by
    dsimp [h]; have : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  obtain ⟨ht1, ht2⟩ := ht
  have hu_ge : ((-(M : ℤ) : ℤ) : ℝ) ≤ t / h + 1 / 2 := by
    have hdiv : -((M : ℝ) + 1 / 2) ≤ t / h := (le_div_iff₀ hh).mpr (by nlinarith)
    push_cast; linarith
  have hfloor_ge : -(M : ℤ) ≤ ⌊t / h + 1 / 2⌋ := Int.le_floor.mpr hu_ge
  rcases eq_or_lt_of_le ht2 with rfl | ht2_lt
  · have hu_eq : (1 : ℝ) / h + 1 / 2 = ((M : ℤ) + 1 : ℤ) := by
      rw [(div_eq_iff hh.ne').mpr (by linarith : (1 : ℝ) = ((M : ℝ) + 1 / 2) * h)]
      push_cast; ring
    have hidx : nearestCoordIdx M 1 = (M : ℤ) := by
      rw [nearestCoordIdx, show (2 / (2 * (M : ℝ) + 1)) = h from rfl, hu_eq, Int.floor_intCast,
        min_eq_left (by omega), max_eq_right (by omega)]
    rw [hidx]; push_cast; rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hu_lt : t / h + 1 / 2 < ((M : ℤ) + 1 : ℤ) := by
      have hdiv : t / h < (M : ℝ) + 1 / 2 := (div_lt_iff₀ hh).mpr (by nlinarith)
      push_cast; linarith
    have hfloor_lt : ⌊t / h + 1 / 2⌋ < (M : ℤ) + 1 := Int.floor_lt.mpr hu_lt
    have hidx : nearestCoordIdx M t = ⌊t / h + 1 / 2⌋ := by
      rw [nearestCoordIdx, show (2 / (2 * (M : ℝ) + 1)) = h from rfl,
        min_eq_right (by omega), max_eq_right hfloor_ge]
    rw [hidx]
    set k : ℤ := ⌊t / h + 1 / 2⌋
    have hlo : (k : ℝ) - 1 / 2 ≤ t / h := by linarith [Int.floor_le (t / h + 1 / 2)]
    have hhi : t / h ≤ (k : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (t / h + 1 / 2)]
    rw [abs_le]
    exact ⟨by nlinarith [(le_div_iff₀ hh).mp hlo], by nlinarith [(div_le_iff₀ hh).mp hhi]⟩

private lemma card_chebShell_le {d m : ℕ} (hm : 1 ≤ m) (j₀ : Fin d → ℤ)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ j ∈ S, Finset.univ.sup (fun i : Fin d ↦ (j i - j₀ i).natAbs) = m) :
    S.card ≤ 2 * d * (2 * m + 1) ^ (d - 1) := by
  let shellFace (i₀ : Fin d) : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦
      if i = i₀ then ({j₀ i₀ - (m : ℤ), j₀ i₀ + (m : ℤ)} : Finset ℤ)
      else Finset.Icc (j₀ i - (m : ℤ)) (j₀ i + (m : ℤ))
  have hsub : S ⊆ Finset.univ.biUnion shellFace := fun j hj ↦ by
    have hsup := hS j hj
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hsup
      simp only [Finset.sup_empty, Nat.bot_eq_zero] at hsup; omega
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun i : Fin d ↦ (j i - j₀ i).natAbs)
    rw [hsup] at hi₀
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    split_ifs with hi
    · subst i
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq_iff.mp hi₀.symm with hpos | hneg
      · right; omega
      · left; omega
    · have hle_nat : (j i - j₀ i).natAbs ≤ m :=
        hsup ▸ Finset.le_sup (f := fun i' : Fin d ↦ (j i' - j₀ i').natAbs) (Finset.mem_univ i)
      obtain ⟨h1, h2⟩ := abs_le.mp
        (by simpa only [Int.natCast_natAbs] using (Int.ofNat_le).mpr hle_nat)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hface_card (i₀ : Fin d) : (shellFace i₀).card ≤ 2 * (2 * m + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hc1 : ({j₀ i₀ - (m : ℤ), j₀ i₀ + (m : ℤ)} : Finset ℤ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hcongr : ∏ x ∈ Finset.univ \ {i₀},
        (if x = i₀ then ({j₀ i₀ - (m : ℤ), j₀ i₀ + (m : ℤ)} : Finset ℤ)
          else Finset.Icc (j₀ x - (m : ℤ)) (j₀ x + (m : ℤ))).card =
        ∏ _ ∈ Finset.univ \ {i₀}, (2 * m + 1) :=
      Finset.prod_congr rfl fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
        simp only [hx.2, ↓reduceIte, Int.card_Icc]; omega
    rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    exact Nat.mul_le_mul_right _ hc1
  calc ∑ i₀ : Fin d, (shellFace i₀).card
      ≤ ∑ _ : Fin d, 2 * (2 * m + 1) ^ (d - 1) := Finset.sum_le_sum fun i₀ _ ↦ hface_card i₀
    _ = 2 * d * (2 * m + 1) ^ (d - 1) := by simp [Nat.mul_comm, Nat.mul_assoc]

/-- **Explicit upper bound on the Voronoi complexity of the hypercube and centered grid.** For
`2 ≤ d` and `1 ≤ M`, `voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M)` is at most
`ENNReal.ofReal ((1 + 2 * d * √d * 6 ^ (d - 1)) * M ^ (d - 1))`. -/
theorem voronoiComplexity_cube_grid_le {d : ℕ} (hd : 2 ≤ d) {M : ℕ} (hM : 1 ≤ M) :
    voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
      ENNReal.ofReal
        ((1 + 2 * (d : ℝ) * Real.sqrt d * (6 : ℝ) ^ (d - 1)) * (M : ℝ) ^ (d - 1)) := by
  have hcompl_ne := cubeUniformMeasure_compl_centeredGrid_ne_zero (d := d) (by omega) M
  rw [voronoiComplexity_def, voronoiComplexityK_def, support_gridUniformMeasure,
    ite_eq_right_iff.mpr fun h0 ↦ (hcompl_ne h0).elim]
  have hae_cube : ∀ᵐ x ∂(cubeUniformMeasure d).restrict
      (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ,
      x ∈ centeredCube d ∧ x ∉ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) :=
    (ae_restrict_of_ae (ae_mem_centeredCube_cubeUniformMeasure d)).and
      (ae_restrict_mem (centeredGrid d M).finite_toSet.isClosed.measurableSet.compl)
  refine essSup_le_of_ae_le _ (hae_cube.mono fun x ⟨hx_cube, hx_not⟩ ↦ ?_)
  rw [voronoiComplexityAt_one_centeredGrid_eq_ofReal hx_not]
  refine ENNReal.ofReal_le_ofReal ?_
  set h : ℝ := 2 / (2 * (M : ℝ) + 1)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  set D : ℝ := Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))
  have hD_nn : 0 ≤ D := Metric.infDist_nonneg
  let j₀ : Fin d → ℤ := fun i ↦ nearestCoordIdx M (x i)
  have hj₀_mem : j₀ ∈ gridIndexSet d M :=
    Fintype.mem_piFinset.mpr fun i ↦ nearestCoordIdx_mem_Icc M (x i)
  have hj₀_coord (i : Fin d) : |x i - centeredGridPt d M j₀ i| ≤ h / 2 := by
    simpa only [centeredGridPt_apply] using
      abs_sub_nearestCoordIdx_le_half (mem_centeredCube_iff.mp hx_cube i)
  have hD_le : D ≤ Real.sqrt d * (h / 2) := by
    have hy₀ : centeredGridPt d M j₀ ∈ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) :=
      Finset.mem_coe.mpr (centeredGridPt_mem_centeredGrid hj₀_mem)
    refine (Metric.infDist_le_dist_of_mem hy₀).trans ?_
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ h / 2),
      ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin d, dist (x i) (centeredGridPt d M j₀ i) ^ 2
        ≤ ∑ _ : Fin d, (h / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) (hj₀_coord i) 2
      _ = (d : ℝ) * (h / 2) ^ 2 := by simp
  let cheb : (Fin d → ℤ) → ℕ := fun j ↦ Finset.univ.sup fun i : Fin d ↦ (j i - j₀ i).natAbs
  have hmaps : ∀ j ∈ gridIndexSet d M, cheb j ∈ Finset.Icc 0 (2 * M) := fun j hj ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.sup_le fun i _ ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hj) i)
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hj₀_mem) i)
      omega⟩
  rw [sum_centeredGrid, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ D * (dist x (centeredGridPt d M j))⁻¹),
    show Finset.Icc 0 (2 * M) = insert 0 (Finset.Icc 1 (2 * M)) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have hm0_le : ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = 0),
      D * (dist x (centeredGridPt d M j))⁻¹ ≤ (M : ℝ) ^ (d - 1) := by
    have hsub0 : (gridIndexSet d M).filter (fun j ↦ cheb j = 0) ⊆ {j₀} := fun j hj ↦ by
      rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]; funext i
      have hi0 : (j i - j₀ i).natAbs ≤ 0 :=
        hj.2 ▸ Finset.le_sup (f := fun i' : Fin d ↦ (j i' - j₀ i').natAbs) (Finset.mem_univ i)
      omega
    have hterm_le (j : Fin d → ℤ) (hj : j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = 0)) :
        D * (dist x (centeredGridPt d M j))⁻¹ ≤ 1 := by
      have hy : centeredGridPt d M j ∈ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.mem_coe.mpr (centeredGridPt_mem_centeredGrid (Finset.mem_filter.mp hj).1)
      have hne_pt : x ≠ centeredGridPt d M j := fun heq ↦ hx_not (heq ▸ hy)
      rw [← div_eq_mul_inv, div_le_one (dist_pos.mpr hne_pt)]
      exact Metric.infDist_le_dist_of_mem hy
    calc ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = 0),
          D * (dist x (centeredGridPt d M j))⁻¹
        ≤ ∑ _ ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = 0), (1 : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton j₀)
      _ ≤ (M : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hM)
  have hshell_le (m : ℕ) (hm_mem : m ∈ Finset.Icc 1 (2 * M)) :
      ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m),
        D * (dist x (centeredGridPt d M j))⁻¹ ≤
        2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ (d - 2) := by
    obtain ⟨hm1, hm2M⟩ := Finset.mem_Icc.mp hm_mem
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpt_le (j : Fin d → ℤ) (hj : j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m)) :
        D * (dist x (centeredGridPt d M j))⁻¹ ≤ Real.sqrt d / (m : ℝ) := by
      have hsup : Finset.univ.sup (fun i : Fin d ↦ (j i - j₀ i).natAbs) = m :=
        (Finset.mem_filter.mp hj).2
      have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ
        (fun i : Fin d ↦ (j i - j₀ i).natAbs)
      rw [hsup] at hi₀
      have habs_int : |(j i₀ : ℝ) - (j₀ i₀ : ℝ)| = (m : ℝ) := by
        rcases Int.natAbs_eq_iff.mp hi₀.symm with hpos | hneg
        · have hsub : (j i₀ : ℝ) - (j₀ i₀ : ℝ) = (m : ℝ) := by exact_mod_cast hpos
          rw [hsub, abs_of_nonneg (Nat.cast_nonneg m)]
        · have hsub : (j i₀ : ℝ) - (j₀ i₀ : ℝ) = -(m : ℝ) := by exact_mod_cast hneg
          rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
      have hgrid_diff : |centeredGridPt d M j i₀ - centeredGridPt d M j₀ i₀| = h * (m : ℝ) := by
        rw [centeredGridPt_apply, centeredGridPt_apply, ← mul_sub, abs_mul, abs_of_pos hh_pos,
          habs_int]
      have hdist_ge : h * ((m : ℝ) / 2) ≤ dist x (centeredGridPt d M j) := by
        have hcoord : |x i₀ - centeredGridPt d M j i₀| ≤ dist x (centeredGridPt d M j) := by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - centeredGridPt d M j) i₀
        have htri : |centeredGridPt d M j i₀ - centeredGridPt d M j₀ i₀| ≤
            |x i₀ - centeredGridPt d M j₀ i₀| + |x i₀ - centeredGridPt d M j i₀| := by
          simpa only [sub_sub_sub_cancel_left] using
            abs_sub (x i₀ - centeredGridPt d M j₀ i₀) (x i₀ - centeredGridPt d M j i₀)
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith [hj₀_coord i₀, show h * ((m : ℝ) / 2) ≤ h * (m : ℝ) - h / 2 by nlinarith]
      calc D * (dist x (centeredGridPt d M j))⁻¹
          ≤ (Real.sqrt d * (h / 2)) * (h * ((m : ℝ) / 2))⁻¹ := by gcongr
        _ = Real.sqrt d / (m : ℝ) := by
            rw [← div_eq_mul_inv]; field_simp [hh_pos.ne', hm_pos.ne']
    have hcard_R : (((gridIndexSet d M).filter (fun j ↦ cheb j = m)).card : ℝ) ≤
        2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
      have hnat : ((gridIndexSet d M).filter (fun j ↦ cheb j = m)).card ≤
          2 * d * (3 * m) ^ (d - 1) :=
        (card_chebShell_le hm1 j₀ _ fun _ hj ↦ (Finset.mem_filter.mp hj).2).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 3 * m) _))
      exact ((Nat.cast_le (α := ℝ)).mpr hnat).trans_eq (by push_cast; ring)
    have hm_pow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    calc ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m),
          D * (dist x (centeredGridPt d M j))⁻¹
        ≤ ∑ _ ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m), (Real.sqrt d / (m : ℝ)) :=
          Finset.sum_le_sum hpt_le
      _ = (((gridIndexSet d M).filter (fun j ↦ cheb j = m)).card : ℝ) *
            (Real.sqrt d / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1)) * (Real.sqrt d / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = 2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
          rw [hm_pow]; field_simp [hm_pos.ne']
      _ ≤ 2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ (d - 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hm_pos.le (by exact_mod_cast hm2M) _) (by positivity)
  have hsum_shells : ∑ m ∈ Finset.Icc 1 (2 * M),
      ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m),
        D * (dist x (centeredGridPt d M j))⁻¹ ≤
      (2 * (d : ℝ) * Real.sqrt d * (6 : ℝ) ^ (d - 1)) * (M : ℝ) ^ (d - 1) := by
    have h6 : (6 : ℝ) ^ (d - 1) = (3 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; norm_num
    have h2M_pow : (2 * (M : ℝ)) * (2 * (M : ℝ)) ^ (d - 2) =
        (2 : ℝ) ^ (d - 1) * (M : ℝ) ^ (d - 1) := by
      rw [← pow_succ', show d - 2 + 1 = d - 1 by omega, mul_pow]
    calc ∑ m ∈ Finset.Icc 1 (2 * M),
          ∑ j ∈ (gridIndexSet d M).filter (fun j ↦ cheb j = m),
            D * (dist x (centeredGridPt d M j))⁻¹
        ≤ ∑ _ ∈ Finset.Icc 1 (2 * M),
            (2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ (d - 2)) :=
          Finset.sum_le_sum hshell_le
      _ = (2 * (M : ℝ)) *
            (2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ (d - 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * M + 1 - 1 = 2 * M by omega, nsmul_eq_mul]
          push_cast; rfl
      _ = (2 * (d : ℝ) * Real.sqrt d * (6 : ℝ) ^ (d - 1)) * (M : ℝ) ^ (d - 1) := by
          rw [h6]
          calc (2 * (M : ℝ)) *
                (2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ (d - 2))
              = (2 * (d : ℝ) * Real.sqrt d * (3 : ℝ) ^ (d - 1)) *
                  ((2 * (M : ℝ)) * (2 * (M : ℝ)) ^ (d - 2)) := by ring
            _ = (2 * (d : ℝ) * Real.sqrt d * ((3 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1))) *
                  (M : ℝ) ^ (d - 1) := by rw [h2M_pow]; ring
  linarith

private lemma le_voronoiComplexity_cube_grid_of_eight_le {d : ℕ} (hd : 2 ≤ d) {M : ℕ}
    (hM : 8 ≤ M) :
    ENNReal.ofReal ((1 / (4 * (8 : ℝ) ^ d * Real.sqrt d)) * (M : ℝ) ^ (d - 1)) ≤
      voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  have hcompl_ne := cubeUniformMeasure_compl_centeredGrid_ne_zero (d := d) (by omega) M
  rw [voronoiComplexity_def, voronoiComplexityK_def, support_gridUniformMeasure,
    ite_eq_right_iff.mpr fun h0 ↦ (hcompl_ne h0).elim]
  set h : ℝ := 2 / (2 * (M : ℝ) + 1)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 8 := by
    dsimp [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (8 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  let i₀ : Fin d := ⟨0, by omega⟩
  let xStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = i₀ then h / 2 else 0)
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Icc (xStar i - h / 8) (xStar i + h / 8)}
  have hA_closed : IsClosed A := by
    have heq : A = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Icc (xStar i - h / 8) (xStar i + h / 8) := by ext x; simp [A]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hA_cube : A ⊆ centeredCube d := fun x hx ↦ mem_centeredCube_iff.mpr fun i ↦ by
    obtain ⟨hx1, hx2⟩ := hx i
    change (if i = i₀ then h / 2 else 0) - h / 8 ≤ x i at hx1
    change x i ≤ (if i = i₀ then h / 2 else 0) + h / 8 at hx2
    split_ifs at hx1 hx2 <;> exact ⟨by linarith, by linarith⟩
  have hA_dist_ge (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ A) (j : Fin d → ℤ) :
      3 * h / 8 ≤ dist x (centeredGridPt d M j) := by
    obtain ⟨hx1, hx2⟩ := hx i₀
    change (if i₀ = i₀ then h / 2 else 0) - h / 8 ≤ x i₀ at hx1
    change x i₀ ≤ (if i₀ = i₀ then h / 2 else 0) + h / 8 at hx2
    simp only [↓reduceIte] at hx1 hx2
    have hcoord : |x i₀ - centeredGridPt d M j i₀| ≤ dist x (centeredGridPt d M j) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - centeredGridPt d M j) i₀
    refine le_trans ?_ hcoord
    rw [centeredGridPt_apply]
    rcases le_or_gt (j i₀) 0 with hj0 | hj1
    · have hmul : h * (j i₀ : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by exact_mod_cast hj0)
      exact le_trans (by linarith) (le_abs_self _)
    · have hmul : h ≤ h * (j i₀ : ℝ) :=
        le_mul_of_one_le_right hh_pos.le (by exact_mod_cast (by omega : (1 : ℤ) ≤ j i₀))
      exact le_trans (by linarith) (neg_le_abs _)
  have hA_disj : A ⊆ (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ := fun x hx hxg ↦ by
    rcases mem_centeredGrid_iff.mp hxg with ⟨j, -, rfl⟩
    have hge := hA_dist_ge _ hx j; rw [dist_self] at hge; linarith
  let μ_restr :=
    (cubeUniformMeasure d).restrict (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  have hA_pos : μ_restr A ≠ 0 := by
    rw [Measure.restrict_apply hA_closed.measurableSet, Set.inter_eq_self_of_subset_left hA_disj,
      cubeUniformMeasure_apply, Set.inter_eq_self_of_subset_left hA_cube, volume_box_Icc]
    have hdiff (i : Fin d) : (xStar i + h / 8) - (xStar i - h / 8) = h / 4 := by ring
    simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))).ne'
      (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) d).ne').ne'
  let Y0Idx : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc ((M / 4 + 1 : ℕ) : ℤ) ((M / 2 : ℕ) : ℤ)
  have hY0_sub : Y0Idx ⊆ gridIndexSet d M := fun j hj ↦ Fintype.mem_piFinset.mpr fun i ↦ by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hj) i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hY0_card : ((M : ℝ) / 8) ^ d ≤ (Y0Idx.card : ℝ) := by
    have hcard_nat : Y0Idx.card = (M / 2 - M / 4) ^ d := by
      rw [Fintype.card_piFinset_const, Int.card_Icc,
        show (((M / 2 : ℕ) : ℤ) + 1 - ((M / 4 + 1 : ℕ) : ℤ)).toNat = M / 2 - M / 4 by omega]
    have hbase_R : (M : ℝ) / 8 ≤ ((M / 2 - M / 4 : ℕ) : ℝ) := by
      have hcast : (M : ℝ) ≤ 8 * ((M / 2 - M / 4 : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : M ≤ 8 * (M / 2 - M / 4))
      linarith
    rw [hcard_nat]
    exact (pow_le_pow_left₀ (by positivity) hbase_R d).trans_eq (by push_cast; rfl)
  set B : ℝ≥0∞ := ENNReal.ofReal ((1 / (4 * (8 : ℝ) ^ d * Real.sqrt d)) * (M : ℝ) ^ (d - 1))
  have hpt_ge (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ A) :
      B ≤ voronoiComplexityAt 1 (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) x := by
    rw [voronoiComplexityAt_one_centeredGrid_eq_ofReal (hA_disj hx)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinf_ge : 3 * h / 8 ≤
        Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) :=
      (Metric.le_infDist (Finset.coe_nonempty.mpr (centeredGrid_nonempty d M))).mpr fun y hy ↦ by
        rcases mem_centeredGrid_iff.mp hy with ⟨j, -, rfl⟩
        exact hA_dist_ge x hx j
    have hdist_le (j : Fin d → ℤ) (hj : j ∈ Y0Idx) :
        dist x (centeredGridPt d M j) ≤ Real.sqrt d := by
      rw [dist_eq_norm]
      refine norm_le_sqrt_of_mem_centeredCube (mem_centeredCube_iff.mpr fun i ↦ ?_)
      obtain ⟨hx1, hx2⟩ := hx i
      change (if i = i₀ then h / 2 else 0) - h / 8 ≤ x i at hx1
      change x i ≤ (if i = i₀ then h / 2 else 0) + h / 8 at hx2
      have hxi : -1 / 2 ≤ x i ∧ x i ≤ 1 / 2 := by
        split_ifs at hx1 hx2 <;> exact ⟨by linarith, by linarith⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hj) i)
      have hyi_nn : 0 ≤ centeredGridPt d M j i := by
        rw [centeredGridPt_apply]
        exact mul_nonneg hh_pos.le (by exact_mod_cast (by omega : (0 : ℤ) ≤ j i))
      have hyi_le : centeredGridPt d M j i ≤ 1 / 2 := by
        rw [centeredGridPt_apply]; dsimp [h]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show 2 * (j i : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 2 * j i ≤ (M : ℤ))]
      simp only [PiLp.sub_apply, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    have hsum_ge : ((M : ℝ) / 8) ^ d * (Real.sqrt d)⁻¹ ≤
        ∑ y ∈ centeredGrid d M, (dist x y)⁻¹ := by
      rw [sum_centeredGrid]
      calc ((M : ℝ) / 8) ^ d * (Real.sqrt d)⁻¹
          ≤ (Y0Idx.card : ℝ) * (Real.sqrt d)⁻¹ :=
            mul_le_mul_of_nonneg_right hY0_card (by positivity)
        _ = ∑ _ ∈ Y0Idx, (Real.sqrt d)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Y0Idx, (dist x (centeredGridPt d M j))⁻¹ := Finset.sum_le_sum fun j hj ↦
            inv_anti₀ (lt_of_lt_of_le (by positivity) (hA_dist_ge x hx j)) (hdist_le j hj)
        _ ≤ ∑ j ∈ gridIndexSet d M, (dist x (centeredGridPt d M j))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hY0_sub fun _ _ _ ↦ inv_nonneg.mpr dist_nonneg
    have hh_ge : (1 / 4) * (M : ℝ)⁻¹ ≤ 3 * h / 8 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hlhs : (1 / 4 : ℝ) * (M : ℝ)⁻¹ = 1 / (4 * (M : ℝ)) := by ring
      have hrhs : 3 * h / 8 = 3 / (4 * (2 * (M : ℝ) + 1)) := by
        dsimp [h]
        have : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hM_pow : (M : ℝ) ^ d = (M : ℝ) ^ (d - 1) * (M : ℝ) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos_of_pos (by positivity)
    calc (1 / (4 * (8 : ℝ) ^ d * Real.sqrt d)) * (M : ℝ) ^ (d - 1)
        = ((1 / 4) * (M : ℝ)⁻¹) * (((M : ℝ) / 8) ^ d * (Real.sqrt d)⁻¹) := by
            rw [div_pow, hM_pow]
            field_simp [hM_pos.ne', hsqrt_pos.ne']
      _ ≤ (3 * h / 8) * (∑ y ∈ centeredGrid d M, (dist x y)⁻¹) :=
            mul_le_mul hh_ge hsum_ge (by positivity) (by positivity)
      _ ≤ Metric.infDist x (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) *
            (∑ y ∈ centeredGrid d M, (dist x y)⁻¹) :=
            mul_le_mul_of_nonneg_right hinf_ge
              (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr dist_nonneg)
  by_contra! hlt
  have hae_le := ae_le_essSup
    (f := voronoiComplexityAt 1 (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))))
    (μ := μ_restr)
  have hsub_null : A ⊆ {x | ¬ voronoiComplexityAt 1
      (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) x ≤
      essSup (voronoiComplexityAt 1 (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))))
        μ_restr} :=
    fun x hx hle ↦ not_le_of_gt (hle.trans_lt hlt) (hpt_ge x hx)
  exact hA_pos (measure_mono_null hsub_null (ae_iff.mp hae_le))

/-- **Explicit lower bound on the Voronoi complexity of the hypercube and centered grid.** For
`2 ≤ d` and `M : ℕ`,
`ENNReal.ofReal ((1 / (4 * 8 ^ d * √d)) * M ^ (d - 1)) ≤ voronoiComplexity (cubeUniformMeasure d)
  (gridUniformMeasure d M)`. -/
theorem le_voronoiComplexity_cube_grid {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ENNReal.ofReal ((1 / (4 * (8 : ℝ) ^ d * Real.sqrt d)) * (M : ℝ) ^ (d - 1)) ≤
      voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  rcases lt_or_ge M 8 with hM_lt | hM_ge
  · refine le_trans ?_
      (one_le_voronoiComplexity (cubeUniformMeasure d) (nonempty_support_gridUniformMeasure d M))
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM_le : (M : ℝ) ^ (d - 1) ≤ (8 : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) (by exact_mod_cast hM_lt.le) _
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt d :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
    have h8_pow : (8 : ℝ) ^ d = (8 : ℝ) ^ (d - 1) * 8 := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hden_ge : (8 : ℝ) ^ (d - 1) ≤ 4 * (8 : ℝ) ^ d * Real.sqrt d := by
      rw [h8_pow]
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ (d - 1) := by positivity
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hM_le.trans hden_ge
  · exact le_voronoiComplexity_cube_grid_of_eight_le hd hM_ge

/-- **Two-sided Voronoi complexity asymptotics for the hypercube and centered grid (`ENNReal`
form).** -/
theorem exists_voronoiComplexity_cube_grid_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M →
      ENNReal.ofReal (c₁ * (M : ℝ) ^ (d - 1)) ≤
        voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
      voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
        ENNReal.ofReal (C₁ * (M : ℝ) ^ (d - 1)) :=
  ⟨1 / (4 * (8 : ℝ) ^ d * Real.sqrt d), by positivity,
    1 + 2 * (d : ℝ) * Real.sqrt d * (6 : ℝ) ^ (d - 1), by positivity,
    fun {M} hM ↦ ⟨le_voronoiComplexity_cube_grid hd M, voronoiComplexity_cube_grid_le hd hM⟩⟩

/-- Real-valued (`toReal`) form of `exists_voronoiComplexity_cube_grid_bounds`. -/
theorem exists_voronoiComplexity_toReal_cube_grid_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M →
      c₁ * (M : ℝ) ^ (d - 1) ≤
        (voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal ∧
      (voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal ≤
        C₁ * (M : ℝ) ^ (d - 1) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbounds⟩ := exists_voronoiComplexity_cube_grid_bounds hd
  refine ⟨c₁, hc₁, C₁, hC₁, fun {M} hM ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds hM
  have hlo' := ENNReal.toReal_mono (voronoiComplexity_cube_grid_ne_top d M) hlo
  have hhi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  rw [ENNReal.toReal_ofReal (by positivity)] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

end VoronoiComplexityAsymptotics

/-! ### 5. Lemma 4.1(iv): 1D CDF Formulas and Half-Space Discrepancy Bridge -/

section DiscrepancyBridge

/-- One-dimensional projected CDF of `cubeUniformMeasure d` along `θ ∈ 𝕊^{d-1}`:
`cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t = vol(halfSpaceCube d θ t) / 2^d`. -/
theorem cdf_map_euclideanSliceMap_cubeUniformMeasure (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t =
      (volume (halfSpaceCube d θ t)).toReal / (2 : ℝ) ^ d := by
  rw [Measure.cdf_map (cubeUniformMeasure d) (euclideanSliceMap d θ)
    (measurable_euclideanSliceMap d θ).aemeasurable t, measureReal_def, cubeUniformMeasure_apply]
  have hinter : euclideanSliceMap d θ ⁻¹' Set.Iic t ∩ centeredCube d = halfSpaceCube d θ t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, euclideanSliceMap_apply,
      mem_halfSpaceCube_iff, and_comm]
  rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    inv_mul_eq_div]

/-- One-dimensional projected CDF of `gridUniformMeasure d M` along `θ ∈ 𝕊^{d-1}`:
`cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t =
  card {y ∈ centeredGrid d M | ⟪θ, y⟫ ≤ t} / (2M + 1)^d`. -/
theorem cdf_map_euclideanSliceMap_gridUniformMeasure (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t =
      (((centeredGrid d M).filter fun y ↦
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) /
        (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by
  rw [Measure.cdf_map (gridUniformMeasure d M) (euclideanSliceMap d θ)
      (measurable_euclideanSliceMap d θ).aemeasurable t, measureReal_def,
    gridUniformMeasure_apply (measurable_euclideanSliceMap d θ measurableSet_Iic)]
  have hsum : ∑ y ∈ centeredGrid d M,
        (euclideanSliceMap d θ ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
      (((centeredGrid d M).filter fun y ↦
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t <;> simp [hy]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Pointwise identity relating the projected CDF difference of `cubeUniformMeasure d` and
`gridUniformMeasure d M` to `halfSpaceDiscrepancy d M θ t / (2M + 1)^d`. -/
theorem abs_cdf_cubeUniformMeasure_sub_gridUniformMeasure (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    |cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t -
        cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t| =
      |halfSpaceDiscrepancy d M θ t| / (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by
  rw [cdf_map_euclideanSliceMap_cubeUniformMeasure, cdf_map_euclideanSliceMap_gridUniformMeasure,
    halfSpaceDiscrepancy_def]
  set N : ℝ := (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_eq : N = (2 * (M : ℝ) + 1) ^ d := by dsimp [N]; push_cast; ring
  have hdiff : (volume (halfSpaceCube d θ t)).toReal / (2 : ℝ) ^ d -
      (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) /
        N =
      -((((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) -
        ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal) / N := by
    rw [div_pow, hN_eq]; field_simp [hN_pos.ne']; ring
  rw [hdiff, neg_div, abs_neg, abs_div, abs_of_pos hN_pos]

/-- **CDF-to-discrepancy upper bound for `1`-sliced Wasserstein distance (`ENNReal` form).** For
`1 ≤ d`, `M : ℕ`, and any uniform bound `B` on the spherical `L^1` half-space discrepancy across
all thresholds `t : ℝ`,
`SW_{1, 1}(cubeUniformMeasure d, gridUniformMeasure d M) ≤ (2 * √d / (2M + 1)^d) * B`. -/
theorem sphericalSlicedWassersteinEDist_cube_grid_le_of_discrepancy {d : ℕ} (hd : 1 ≤ d) (M : ℕ)
    {B : ℝ}
    (hB : ∀ t : ℝ,
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤ B) :
    sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
      ENNReal.ofReal ((2 * Real.sqrt d / (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) * B) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hB 0)
  set N : ℝ := (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  let I : Set ℝ := Set.Icc (-Real.sqrt d) (Real.sqrt d)
  rw [sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf]
  have dinner (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∫⁻ t, ‖cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t -
          cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t‖ₑ) =
        ∫⁻ t in I, ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_cdf_cubeUniformMeasure_sub_gridUniformMeasure]
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      rcases lt_or_ge t (-Real.sqrt d) with hlt | hge
      · rw [halfSpaceDiscrepancy_eq_zero_of_lt d M θ hlt, abs_zero, zero_div, ENNReal.ofReal_zero]
      · have hgt : Real.sqrt d < t := by by_contra! hle; exact ht ⟨hge, hle⟩
        rw [halfSpaceDiscrepancy_eq_zero_of_le d M θ hgt.le, abs_zero, zero_div,
          ENNReal.ofReal_zero]
  simp_rw [dinner]
  have hm_prod : Measurable (Function.uncurry
      fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) ↦
        ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (measurable_uncurry_halfSpaceDiscrepancy d M)).div_const N)
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  have hθ_bound (t : ℝ) :
      (∫⁻ θ, ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) ∂σ) ≤
        ENNReal.ofReal (B / N) := by
    have hpull (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) =
          ENNReal.ofReal N⁻¹ * ENNReal.ofReal |halfSpaceDiscrepancy d M θ t| := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le)]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_halfSpaceDiscrepancy d M t)
        (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le), ← div_eq_inv_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB t) hN_pos.le)
  calc ∫⁻ t in I, (∫⁻ θ, ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) ∂σ)
      ≤ ∫⁻ _ in I, ENNReal.ofReal (B / N) := lintegral_mono hθ_bound
    _ = ENNReal.ofReal (B / N) * volume I := setLIntegral_const I _
    _ = ENNReal.ofReal ((2 * Real.sqrt d / N) * B) := by
        rw [Real.volume_Icc, show Real.sqrt d - -Real.sqrt d = 2 * Real.sqrt d by ring,
          ← ENNReal.ofReal_mul (div_nonneg hB_nn hN_pos.le)]
        congr 1; ring

/-- Real-valued (`toReal`) form of `sphericalSlicedWassersteinEDist_cube_grid_le_of_discrepancy`. -/
theorem sphericalSlicedWassersteinEDist_toReal_cube_grid_le_of_discrepancy {d : ℕ} (hd : 1 ≤ d)
    (M : ℕ) {B : ℝ}
    (hB : ∀ t : ℝ,
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤ B) :
    (sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal ≤
      (2 * Real.sqrt d / (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) * B := by
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hB 0)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (sphericalSlicedWassersteinEDist_cube_grid_le_of_discrepancy hd M hB)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

end DiscrepancyBridge

end Papers.arxiv_2608_13374
