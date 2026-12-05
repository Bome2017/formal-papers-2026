module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Directional Cone Measure and Planar Transfer Theorem

Formalization of Section 2 (`\label{sec:cone}`, Theorem 2.1) of Stanley Rabinowitz,
*The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`), under standard Lean axioms:

* **Unit direction and perpendicular side distances**: `dir` (`\eqref{sec:cone}`), `sideDist`
  with positivity (`sideDist_pos`), orthogonal-projection characterization
  (`sideDist_eq_dist_orthogonalProjection`), and the area normalization identity
  `∑ i, sideDist o poly O i * poly.edgeLength i = 2 * volume.real (poly.hull ℝ)`
  (`sum_sideDist_mul_edgeLength`).
* **Polygonal probability measures**: `uniformAreaMeasure`, `coneMeasure`
  (`\eqref{eq:boundarydensity}`), and `normalizedArclengthMeasure` along unit-speed arclength
  parameterizations `edgeArcParam`, together with `IsProbabilityMeasure` instances.
* **Planar directional transfer (Theorem 2.1, `\label{thm:transfer}`)**:
  `map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure`.
-/

@[expose] public section

open Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2608_27491

/-! ### Section 1: Unit Direction Map and Perpendicular Side Distances -/

section DirectionAndSideDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit direction vector `(X - O) / ‖X - O‖` from `O` toward `X` (totalized to `0` at `X = O`). -/
noncomputable def dir (O X : E) : E :=
  ‖X - O‖⁻¹ • (X - O)

/-- Definitional unfolding of `dir`. -/
theorem dir_def (O X : E) : dir O X = ‖X - O‖⁻¹ • (X - O) := rfl

/-- For `X ≠ O`, `dir O X` has Euclidean norm `1`. -/
theorem norm_dir_of_ne {O X : E} (hX : X ≠ O) : ‖dir O X‖ = 1 := by
  rw [dir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hX))]

/-- Scaling a ray from `O` by a positive scalar `y > 0` leaves `dir O` invariant. -/
theorem dir_vadd_smul {O v : E} {y : ℝ} (hy : 0 < y) :
    dir O (O + y • v) = dir O (O + v) := by
  simp only [dir_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hy,
    mul_inv, smul_smul]
  congr 1
  field_simp

/-- `dir O` is Borel measurable on any normed space. -/
theorem measurable_dir [MeasurableSpace E] [BorelSpace E] (O : E) : Measurable (dir O) := by
  unfold dir
  exact (measurable_inv.comp
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).smul
    (continuous_id.sub continuous_const).measurable

/-- The affine span of side `i` of `poly` is the line through `poly i` and
`poly (finRotate n i)`. -/
theorem affineSpan_edgeSet_eq {n : ℕ} (poly : Polygon E n) (i : Fin n) :
    affineSpan ℝ (poly.edgeSet ℝ i) = line[ℝ, poly i, poly (finRotate n i)] := by
  refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_pair_le_of_mem_of_mem
    (subset_affineSpan ℝ _ (poly.apply_mem_edgeSet_self ℝ i))
    (subset_affineSpan ℝ _ (poly.apply_finRotate_mem_edgeSet ℝ i)))
  rintro _ ⟨t, -, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair t (poly i) (poly (finRotate n i))

variable [Fact (Module.finrank ℝ E = 2)]

/-- Perpendicular distance `d_i` from `O` to the oriented supporting line of side `i` of `poly`. -/
noncomputable def sideDist (o : Orientation ℝ E (Fin 2)) {n : ℕ} (poly : Polygon E n) (O : E)
    (i : Fin n) : ℝ :=
  o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i) (O - poly i)

/-- Definitional unfolding of `sideDist`. -/
theorem sideDist_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (poly : Polygon E n) (O : E)
    (i : Fin n) :
    sideDist o poly O i =
      o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i) (O - poly i) := rfl

/-- For a strictly positively convex polygon and an interior point `O`,
`sideDist o poly O i > 0`. -/
theorem sideDist_pos {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) (i : Fin n) :
    0 < sideDist o poly O i := by
  have hlen : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hmem : O ∈ poly.openEdgeHalfPlane o i := by
    rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hO
    exact hO i
  rw [sideDist_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hlen) (Polygon.mem_openEdgeHalfPlane_iff.mp hmem)

/-- `sideDist o poly O i` equals the Euclidean distance from `O` to any perpendicular foot `P`
on the line containing side `i`. -/
theorem sideDist_eq_dist_of_inner_eq_zero {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O P : E}
    (hO : O ∈ interior (poly.hull ℝ)) (i : Fin n)
    (hP : P ∈ affineSpan ℝ (poly.edgeSet ℝ i)) (horth : ⟪poly.edgeVec i, O - P⟫ = 0) :
    sideDist o poly O i = dist O P := by
  have hL : affineSpan ℝ (poly.edgeSet ℝ i) = line[ℝ, poly i, poly (finRotate n i)] :=
    affineSpan_edgeSet_eq poly i
  have hpi_mem : poly i ∈ affineSpan ℝ (poly.edgeSet ℝ i) :=
    subset_affineSpan ℝ _ (poly.apply_mem_edgeSet_self ℝ i)
  have hdir : (affineSpan ℝ (poly.edgeSet ℝ i)).direction = ℝ ∙ poly.edgeVec i := by
    rw [hL, direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev, ← Polygon.edgeVec_def]
    ext x
    simp only [Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg]⟩,
      fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg, neg_neg]⟩⟩
  have hP_span : P - poly i ∈ ℝ ∙ poly.edgeVec i :=
    hdir ▸ AffineSubspace.vsub_mem_direction hP hpi_mem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hP_span
  have harea_P : o.areaForm (poly.edgeVec i) (O - poly i) =
      o.areaForm (poly.edgeVec i) (O - P) := by
    have hsplit : O - poly i = (O - P) + (P - poly i) :=
      (sub_add_sub_cancel O P (poly i)).symm
    rw [hsplit, map_add, ← ht, map_smul, o.areaForm_apply_self, smul_zero, add_zero]
  have hlag := o.inner_mul_inner_add_areaForm_mul_areaForm (poly.edgeVec i) (O - P) (O - P)
  rw [horth, zero_mul, zero_add, real_inner_self_eq_norm_sq] at hlag
  have hlen_eq : poly.edgeLength i = ‖poly.edgeVec i‖ := poly.edgeLength_eq_norm_edgeVec i
  have hlen_pos : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hsq : (sideDist o poly O i) ^ 2 = (dist O P) ^ 2 := by
    rw [sideDist_def, map_smul, LinearMap.smul_apply, smul_eq_mul, harea_P, mul_pow,
      show (o.areaForm (poly.edgeVec i) (O - P)) ^ 2 =
        o.areaForm (poly.edgeVec i) (O - P) * o.areaForm (poly.edgeVec i) (O - P) from sq _,
      hlag, hlen_eq, dist_eq_norm, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 (hlen_eq ▸ hlen_pos.ne'))]
  exact (sq_eq_sq₀ (sideDist_pos hconv hO i).le dist_nonneg).mp hsq

/-- Normalization identity `\sum_{i=1}^n d_i |S_i| = 2 K` (`\eqref{eq:boundarydensity}`). -/
theorem sum_sideDist_mul_edgeLength [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) (O : E) :
    ∑ i : Fin n, sideDist o poly O i * poly.edgeLength i = 2 * volume.real (poly.hull ℝ) := by
  have hterm : ∀ i : Fin n,
      sideDist o poly O i * poly.edgeLength i = o.areaForm (poly.edgeVec i) (O - poly i) := by
    intro i
    have hlen_ne : poly.edgeLength i ≠ 0 :=
      ((poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)).ne'
    rw [sideDist_def, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm _ (poly.edgeLength i),
      ← mul_assoc, mul_inv_cancel₀ hlen_ne, one_mul]
  simp_rw [hterm]
  have hshoelace : ∑ i : Fin n, o.areaForm (poly.edgeVec i) (O - poly i) =
      poly.shoelace o.areaForm := by
    rw [poly.shoelace_eq_sum_vsub_edge (fun v ↦ o.areaForm_apply_self v) O]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change o.areaForm (poly.edgeVec i) (O - poly i) =
      o.areaForm (poly i - O) (poly.edgeVec i)
    rw [o.areaForm_swap, ← neg_sub, map_neg, LinearMap.neg_apply, neg_neg]
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : Module.finrank ℝ E = 2),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hshoelace, ← hvol_eq, hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea,
    Polygon.signedArea_def]
  ring

end DirectionAndSideDist

/-! ### Section 2: Arclength Parameterization and Polygonal Probability Measures -/

section PolygonalMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit-speed arclength parameterization along side `i` of `poly` on `[0, poly.edgeLength i]`. -/
noncomputable def edgeArcParam {n : ℕ} (poly : Polygon E n) (i : Fin n) (s : ℝ) : E :=
  poly i + (s / poly.edgeLength i) • poly.edgeVec i

/-- Definitional unfolding of `edgeArcParam`. -/
theorem edgeArcParam_def {n : ℕ} (poly : Polygon E n) (i : Fin n) (s : ℝ) :
    edgeArcParam poly i s = poly i + (s / poly.edgeLength i) • poly.edgeVec i := rfl

/-- `edgeArcParam poly i s` coincides with `poly.edgePath ℝ i (s / poly.edgeLength i)`. -/
theorem edgeArcParam_eq_edgePath {n : ℕ} (poly : Polygon E n) (i : Fin n) (s : ℝ) :
    edgeArcParam poly i s = poly.edgePath ℝ i (s / poly.edgeLength i) := by
  rw [edgeArcParam_def, Polygon.edgePath, AffineMap.lineMap_apply, ← Polygon.edgeVec_def,
    vadd_eq_add, add_comm]

/-- For `0 < poly.edgeLength i` and `s ∈ [0, poly.edgeLength i]`, `edgeArcParam poly i s` lies on
side `i` of `poly`. -/
theorem edgeArcParam_mem_edgeSet {n : ℕ} {poly : Polygon E n} {i : Fin n}
    (hlen : 0 < poly.edgeLength i) {s : ℝ} (hs : s ∈ Set.Icc 0 (poly.edgeLength i)) :
    edgeArcParam poly i s ∈ poly.edgeSet ℝ i := by
  rw [edgeArcParam_eq_edgePath]
  exact poly.edgePath_mem_edgeSet i ⟨div_nonneg hs.1 hlen.le, (div_le_one hlen).mpr hs.2⟩

/-- For `0 < poly.edgeLength i` and `s ∈ [0, poly.edgeLength i]`, `edgeArcParam poly i s` lies on
`poly.boundary ℝ`. -/
theorem edgeArcParam_mem_boundary {n : ℕ} {poly : Polygon E n} {i : Fin n}
    (hlen : 0 < poly.edgeLength i) {s : ℝ} (hs : s ∈ Set.Icc 0 (poly.edgeLength i)) :
    edgeArcParam poly i s ∈ poly.boundary ℝ :=
  mem_iUnion.mpr ⟨i, edgeArcParam_mem_edgeSet hlen hs⟩

/-- `edgeArcParam poly i` is continuous and therefore Borel measurable. -/
theorem measurable_edgeArcParam [MeasurableSpace E] [BorelSpace E] {n : ℕ} (poly : Polygon E n)
    (i : Fin n) : Measurable (edgeArcParam poly i) := by
  unfold edgeArcParam
  exact (continuous_const.add ((continuous_id.div_const _).smul continuous_const)).measurable

/-- When side `i` has positive length, `edgeArcParam poly i` is injective. -/
theorem injective_edgeArcParam {n : ℕ} {poly : Polygon E n} {i : Fin n}
    (hlen : 0 < poly.edgeLength i) : Function.Injective (edgeArcParam poly i) := by
  intro s₁ s₂ h
  simp only [edgeArcParam_def, add_right_inj] at h
  have hv : poly.edgeVec i ≠ 0 := by
    rw [← norm_ne_zero_iff, ← poly.edgeLength_eq_norm_edgeVec]
    exact hlen.ne'
  exact (div_left_inj₀ hlen.ne').mp (smul_left_injective ℝ hv h)

/-- Uniform area probability measure on `poly.hull ℝ`. -/
noncomputable def uniformAreaMeasure [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (poly : Polygon E n) : MeasureTheory.Measure E :=
  (MeasureTheory.volume (poly.hull ℝ))⁻¹ • MeasureTheory.volume.restrict (poly.hull ℝ)

/-- Definitional unfolding of `uniformAreaMeasure`. -/
theorem uniformAreaMeasure_def [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (poly : Polygon E n) :
    uniformAreaMeasure poly =
      (MeasureTheory.volume (poly.hull ℝ))⁻¹ • MeasureTheory.volume.restrict (poly.hull ℝ) := rfl

/-- `uniformAreaMeasure poly` is a probability measure whenever `poly` is strictly positively
convex. -/
theorem isProbabilityMeasure_uniformAreaMeasure [Fact (Module.finrank ℝ E = 2)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) :
    MeasureTheory.IsProbabilityMeasure (uniformAreaMeasure poly) := by
  refine ⟨?_⟩
  rw [uniformAreaMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : Module.finrank ℝ E = 2),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hvol : volume (poly.hull ℝ) = ENNReal.ofReal (poly.signedArea o) :=
    hvol_eq ▸ hconv.euclideanHausdorffMeasure_hull_eq_ofReal_signedArea
  rw [hvol, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hconv.signedArea_pos).ne'
    ENNReal.ofReal_ne_top]

/-- Normalized planar cone measure `\mu_O` (`\eqref{eq:boundarydensity}`) supported on
`poly.boundary ℝ`. -/
noncomputable def coneMeasure [Fact (Module.finrank ℝ E = 2)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (poly : Polygon E n) (O : E) : MeasureTheory.Measure E :=
  ∑ i : Fin n,
    ENNReal.ofReal (sideDist o poly O i / (2 * MeasureTheory.volume.real (poly.hull ℝ))) •
      (MeasureTheory.volume.restrict (Set.Icc 0 (poly.edgeLength i))).map (edgeArcParam poly i)

/-- Definitional unfolding of `coneMeasure`. -/
theorem coneMeasure_def [Fact (Module.finrank ℝ E = 2)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (poly : Polygon E n) (O : E) :
    coneMeasure o poly O =
      ∑ i : Fin n,
        ENNReal.ofReal (sideDist o poly O i / (2 * MeasureTheory.volume.real (poly.hull ℝ))) •
          (MeasureTheory.volume.restrict (Set.Icc 0 (poly.edgeLength i))).map
            (edgeArcParam poly i) := rfl

/-- Evaluation of a finite sum of measures on a set. -/
theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `coneMeasure o poly O` is a probability measure when `poly` is strictly positively convex and
`O ∈ interior (poly.hull ℝ)`. -/
theorem isProbabilityMeasure_coneMeasure [Fact (Module.finrank ℝ E = 2)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    MeasureTheory.IsProbabilityMeasure (coneMeasure o poly O) := by
  refine ⟨?_⟩
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : Module.finrank ℝ E = 2),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hvol_real : volume.real (poly.hull ℝ) = poly.signedArea o :=
    hvol_eq ▸ hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea
  have harea_pos : 0 < 2 * volume.real (poly.hull ℝ) := by
    rw [hvol_real]; linarith [hconv.signedArea_pos]
  rw [coneMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ i : Fin n,
      (ENNReal.ofReal (sideDist o poly O i / (2 * volume.real (poly.hull ℝ))) •
        (volume.restrict (Set.Icc 0 (poly.edgeLength i))).map (edgeArcParam poly i)) Set.univ =
      ENNReal.ofReal ((sideDist o poly O i * poly.edgeLength i) /
        (2 * volume.real (poly.hull ℝ))) := by
    intro i
    rw [smul_apply, Measure.map_apply (measurable_edgeArcParam poly i) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (div_nonneg (sideDist_pos hconv hO i).le harea_pos.le),
      div_mul_eq_mul_div]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg
      (mul_nonneg (sideDist_pos hconv hO i).le (poly.edgeLength_nonneg i)) harea_pos.le),
    ← Finset.sum_div, sum_sideDist_mul_edgeLength hconv O, div_self harea_pos.ne',
    ENNReal.ofReal_one]

/-- Normalized boundary arclength measure on `poly.boundary ℝ`. -/
noncomputable def normalizedArclengthMeasure [MeasurableSpace E] {n : ℕ} (poly : Polygon E n) :
    MeasureTheory.Measure E :=
  ∑ i : Fin n,
    ENNReal.ofReal (1 / poly.perimeter) •
      (MeasureTheory.volume.restrict (Set.Icc 0 (poly.edgeLength i))).map (edgeArcParam poly i)

/-- Definitional unfolding of `normalizedArclengthMeasure`. -/
theorem normalizedArclengthMeasure_def [MeasurableSpace E] {n : ℕ} (poly : Polygon E n) :
    normalizedArclengthMeasure poly =
      ∑ i : Fin n,
        ENNReal.ofReal (1 / poly.perimeter) •
          (MeasureTheory.volume.restrict (Set.Icc 0 (poly.edgeLength i))).map
            (edgeArcParam poly i) := rfl

/-- A strictly positively convex polygon has strictly positive perimeter. -/
theorem perimeter_pos_of_isStrictlyPosConvex [Fact (Module.finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < poly.perimeter := by
  have hn3 : 3 ≤ n := hconv.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [Polygon.perimeter_def]
  exact Finset.sum_pos (fun i _ ↦ (poly.edgeLength_pos_iff i).mpr
    (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)) ⟨i₀, Finset.mem_univ _⟩

/-- `normalizedArclengthMeasure poly` is a probability measure whenever `poly` is strictly
positively convex. -/
theorem isProbabilityMeasure_normalizedArclengthMeasure [Fact (Module.finrank ℝ E = 2)]
    [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) :
    MeasureTheory.IsProbabilityMeasure (normalizedArclengthMeasure poly) := by
  refine ⟨?_⟩
  have hperim_pos : 0 < poly.perimeter := perimeter_pos_of_isStrictlyPosConvex hconv
  rw [normalizedArclengthMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ i : Fin n,
      (ENNReal.ofReal (1 / poly.perimeter) •
        (volume.restrict (Set.Icc 0 (poly.edgeLength i))).map (edgeArcParam poly i)) Set.univ =
      ENNReal.ofReal (poly.edgeLength i / poly.perimeter) := by
    intro i
    rw [smul_apply, Measure.map_apply (measurable_edgeArcParam poly i) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr hperim_pos.le), one_div_mul_eq_div]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (poly.edgeLength_nonneg i) hperim_pos.le),
    ← Finset.sum_div, ← Polygon.perimeter_def, div_self hperim_pos.ne', ENNReal.ofReal_one]

end PolygonalMeasures

/-! ### Section 3: Planar Directional Cone-Measure Transfer (Theorem 2.1) -/

section TransferTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

private def sectorHull {n : ℕ} (poly : Polygon E n) (O : E) (i : Fin n) : Set E :=
  convexHull ℝ ({O, poly i, poly (finRotate n i)} : Set E)

omit [Fact (Module.finrank ℝ E = 2)] in
private lemma mem_sectorHull_iff {n : ℕ} {poly : Polygon E n} {O : E} {i : Fin n} {x : E} :
    x ∈ sectorHull poly O i ↔
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        x = w₀ • O + w₁ • poly i + w₂ • poly (finRotate n i) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let C : Set E := {y : E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ y = w₀ • O + w₁ • poly i + w₂ • poly (finRotate n i)}
    have hsub : sectorHull poly O i ⊆ C := by
      refine convexHull_min ?_ ?_
      · rintro y (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      · rintro y₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
          y₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · linear_combination u * hasum + v * hbsum + huv
        · simp only [smul_add, add_smul, smul_smul]; abel
    exact hsub hx
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    rw [sectorHull, mem_convexHull_iff]
    intro t hsub hconv_t
    have hO : O ∈ t := hsub (mem_insert _ _)
    have hpi : poly i ∈ t := hsub (mem_insert_of_mem _ (mem_insert _ _))
    have hpir : poly (finRotate n i) ∈ t :=
      hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    by_cases h12 : w₁ + w₂ = 0
    · have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      have hw0_1 : w₀ = 1 := by linarith
      simpa [hw0_1, hw1_0, hw2_0] using hO
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hz : (w₁ / (w₁ + w₂)) • poly i + (w₂ / (w₁ + w₂)) • poly (finRotate n i) ∈ t :=
        hconv_t hpi hpir (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le)
          (by rw [← add_div, div_self h12_pos.ne'])
      have hcomb := hconv_t hO hz hw₀ h12_pos.le (by linarith : w₀ + (w₁ + w₂) = 1)
      convert hcomb using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
        mul_div_cancel₀ _ h12_pos.ne', add_assoc]

private lemma hull_eq_iUnion_sectorHull {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O : E}
    (hO : O ∈ interior (poly.hull ℝ)) :
    poly.hull ℝ = ⋃ i : Fin n, sectorHull poly O i := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ convexHull_min ?_
    (poly.convex_hull ℝ))
  · by_cases hxO : x = O
    · have hn3 : 3 ≤ n := hconv.three_le
      let i₀ : Fin n := ⟨0, by omega⟩
      exact mem_iUnion.mpr ⟨i₀, hxO ▸ subset_convexHull ℝ _ (mem_insert _ _)⟩
    · let γ : ℝ → E := fun t ↦ O + t • (x - O)
      have hγ_cont : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      let Tset : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ t ∈ poly.hull ℝ}
      have h1 : (1 : ℝ) ∈ Tset := ⟨zero_le_one, by simp [γ, hx]⟩
      obtain ⟨C, hC⟩ := poly.isBounded_hull.subset_closedBall O
      have hbdd : BddAbove Tset := by
        refine ⟨max C 0 / ‖x - O‖, fun t ht ↦ ?_⟩
        have hdist : dist (γ t) O ≤ C := Metric.mem_closedBall.mp (hC ht.2)
        have hnorm : t * ‖x - O‖ ≤ max C 0 := by
          rw [dist_eq_norm, show γ t - O = t • (x - O) by simp [γ], norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht.1] at hdist
          exact hdist.trans (le_max_left C 0)
        exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxO))).mpr hnorm
      have hclosed : IsClosed Tset :=
        isClosed_Ici.inter (poly.isCompact_hull.isClosed.preimage hγ_cont)
      set tStar : ℝ := sSup Tset
      have ht_mem : tStar ∈ Tset := hclosed.csSup_mem ⟨1, h1⟩ hbdd
      have ht_ge1 : 1 ≤ tStar := le_csSup hbdd h1
      have ht_pos : 0 < tStar := by linarith
      have hnot_int : γ tStar ∉ interior (poly.hull ℝ) := by
        intro hint
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hγ_cont).mem_nhds hint)
        have hu_mem : tStar + δ / 2 ∈ Tset := ⟨by linarith, interior_subset (hball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith))⟩
        linarith [le_csSup hbdd hu_mem]
      have hz_bdry : γ tStar ∈ poly.boundary ℝ := by
        rw [← hconv.frontier_hull_eq_boundary]
        exact ⟨subset_closure ht_mem.2, hnot_int⟩
      obtain ⟨i, u, hu, hzu⟩ := Polygon.mem_boundary_iff.mp hz_bdry
      refine mem_iUnion.mpr ⟨i, mem_sectorHull_iff.mpr ?_⟩
      refine ⟨1 - tStar⁻¹, tStar⁻¹ * (1 - u), tStar⁻¹ * u,
        sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_ge1),
        mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hu.2),
        mul_nonneg (inv_nonneg.mpr ht_pos.le) hu.1, by ring, ?_⟩
      have hline : (1 - u) • poly i + u • poly (finRotate n i) = O + tStar • (x - O) := by
        simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, γ] using hzu
      have hmul := congrArg (fun v : E ↦ tStar⁻¹ • v) hline
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hmul
      calc x = (1 - tStar⁻¹) • O + (tStar⁻¹ • O + (x - O)) := by rw [sub_smul, one_smul]; abel
        _ = (1 - tStar⁻¹) • O + (tStar⁻¹ * (1 - u)) • poly i +
              (tStar⁻¹ * u) • poly (finRotate n i) := by rw [← hmul, add_assoc]
  · rintro y (rfl | rfl | rfl)
    exacts [interior_subset hO, poly.apply_mem_hull ℝ i, poly.apply_mem_hull ℝ (finRotate n i)]

private noncomputable def sectorParam {n : ℕ} (poly : Polygon E n) (O : E) (i : Fin n)
    (p : ℝ × ℝ) : E :=
  O + p.1 • (edgeArcParam poly i p.2 - O)

omit [Fact (Module.finrank ℝ E = 2)] in
private lemma image_sectorParam_eq {n : ℕ} {poly : Polygon E n} {O : E} {i : Fin n}
    (hlen : 0 < poly.edgeLength i) (hO_not : O ∉ poly.edgeSet ℝ i) :
    sectorParam poly O i '' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (poly.edgeLength i)) =
      sectorHull poly O i \ {O} := by
  ext x
  simp only [mem_image, mem_prod, mem_Ioc, mem_Icc, mem_sdiff, mem_singleton_iff,
    mem_sectorHull_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y, s⟩, ⟨⟨hy0, hy1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
    refine ⟨⟨1 - y, y * (1 - s / poly.edgeLength i), y * (s / poly.edgeLength i),
      sub_nonneg.mpr hy1, mul_nonneg hy0.le (sub_nonneg.mpr ((div_le_one hlen).mpr hs1)),
      mul_nonneg hy0.le (div_nonneg hs0 hlen.le), by ring, ?_⟩, ?_⟩
    · dsimp [sectorParam, edgeArcParam]
      rw [Polygon.edgeVec_def, vsub_eq_sub]
      module
    · intro hO_eq
      have h0 : y • (edgeArcParam poly i s - O) = 0 := by
        dsimp [sectorParam] at hO_eq; exact add_eq_left.mp hO_eq
      exact hO_not ((sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hy0.ne')) ▸
        edgeArcParam_mem_edgeSet hlen ⟨hs0, hs1⟩)
  · rintro ⟨⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩, hxO⟩
    have hy_pos : 0 < w₁ + w₂ := by
      refine lt_of_le_of_ne (by linarith) fun h0 ↦ hxO ?_
      have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      simp [show w₀ = 1 by linarith, hw1_0, hw2_0]
    refine ⟨⟨w₁ + w₂, (w₂ / (w₁ + w₂)) * poly.edgeLength i⟩,
      ⟨⟨hy_pos, by linarith⟩, ⟨mul_nonneg (div_nonneg hw₂ hy_pos.le) hlen.le,
        mul_le_of_le_one_left hlen.le (div_le_one_of_le₀ (by linarith) hy_pos.le)⟩⟩, ?_⟩
    dsimp [sectorParam, edgeArcParam]
    rw [mul_div_cancel_right₀ _ hlen.ne', smul_sub, smul_add, smul_smul,
      mul_div_cancel₀ _ hy_pos.ne', Polygon.edgeVec_def, vsub_eq_sub, smul_sub,
      show w₀ = 1 - (w₁ + w₂) by linarith]
    module

private lemma injOn_sectorParam {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) (i : Fin n) :
    Set.InjOn (sectorParam poly O i)
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (poly.edgeLength i)) := by
  rintro ⟨y₁, s₁⟩ ⟨⟨hy1_pos, _⟩, _⟩ ⟨y₂, s₂⟩ ⟨⟨hy2_pos, _⟩, _⟩ heq
  have hlen : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have harea_edge : ∀ s : ℝ,
      o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i) (edgeArcParam poly i s - O) =
        -sideDist o poly O i := by
    intro s
    have hsplit : edgeArcParam poly i s - O =
        (s / poly.edgeLength i) • poly.edgeVec i - (O - poly i) := by
      dsimp [edgeArcParam]; abel
    calc o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i) (edgeArcParam poly i s - O)
        = o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i)
            ((s / poly.edgeLength i) • poly.edgeVec i - (O - poly i)) := by rw [hsplit]
      _ = (s / poly.edgeLength i) *
            o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i) (poly.edgeVec i) -
            sideDist o poly O i := by
          rw [map_sub, map_smul, smul_eq_mul, sideDist_def]
      _ = -sideDist o poly O i := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, o.areaForm_apply_self,
            mul_zero, mul_zero, zero_sub]
  have hvsub : y₁ • (edgeArcParam poly i s₁ - O) = y₂ • (edgeArcParam poly i s₂ - O) := by
    simpa [sectorParam] using heq
  have happly := congrArg (o.areaForm ((poly.edgeLength i)⁻¹ • poly.edgeVec i)) hvsub
  rw [map_smul (o.areaForm _), map_smul (o.areaForm _), smul_eq_mul, smul_eq_mul,
    harea_edge, harea_edge] at happly
  have hy_eq : y₁ = y₂ := mul_right_cancel₀ (neg_ne_zero.mpr (sideDist_pos hconv hO i).ne') happly
  subst hy_eq
  have hsub_eq : edgeArcParam poly i s₁ - O = edgeArcParam poly i s₂ - O :=
    smul_right_injective E hy1_pos.ne' hvsub
  exact Prod.ext rfl (injective_edgeArcParam hlen (sub_left_injective hsub_eq))

private lemma lintegral_Ioc_zero_one :
    (∫⁻ y : ℝ in Set.Ioc 0 1, ENNReal.ofReal y) = ENNReal.ofReal (1 / 2) := by
  have hint : ∫ y : ℝ in (0 : ℝ)..1, y = 1 / 2 := by rw [integral_id]; norm_num
  have h1 : (∫⁻ y : ℝ in Set.Ioc 0 1, ENNReal.ofReal y) =
      ENNReal.ofReal (∫ y : ℝ in Set.Ioc 0 1, y) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hy ↦ hy.1.le)).symm
  rw [h1, ← intervalIntegral.integral_of_le zero_le_one, hint]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_affineSpan_pair_eq_zero (a b : E) :
    volume (line[ℝ, a, b] : Set E) = 0 := by
  refine Measure.addHaar_affineSubspace volume line[ℝ, a, b] fun htop ↦ ?_
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hdir : Module.finrank ℝ line[ℝ, a, b].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hab : a -ᵥ b = 0
    · rw [hab, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hab).le
  rw [htop, AffineSubspace.direction_top, finrank_top, hfin] at hdir
  omega

private lemma volume_inter_sectorHull_eq_zero {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O : E}
    (hO : O ∈ interior (poly.hull ℝ)) {i j : Fin n} (hij : i ≠ j) :
    volume (sectorHull poly O i ∩ sectorHull poly O j) = 0 := by
  have hsub : sectorHull poly O i ∩ sectorHull poly O j ⊆
      (line[ℝ, O, poly i] : Set E) ∪ (line[ℝ, O, poly (finRotate n i)] : Set E) ∪
        (line[ℝ, poly i, poly (finRotate n i)] : Set E) := by
    rintro x ⟨hxi, hxj⟩
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_eq⟩ := mem_sectorHull_iff.mp hxi
    obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu_sum, hx_eq'⟩ := mem_sectorHull_iff.mp hxj
    by_cases hw0_0 : w₀ = 0
    · right; rw [hx_eq, hw0_0, zero_smul, zero_add, show w₁ = 1 - w₂ by linarith,
        ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair w₂ _ _
    by_cases hw1_0 : w₁ = 0
    · left; right; rw [hx_eq, hw1_0, zero_smul, add_zero, show w₀ = 1 - w₂ by linarith,
        ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair w₂ _ _
    by_cases hw2_0 : w₂ = 0
    · left; left; rw [hx_eq, hw2_0, zero_smul, add_zero, show w₀ = 1 - w₁ by linarith,
        ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair w₁ _ _
    exfalso
    have hw₀_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm hw0_0)
    have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm hw1_0)
    have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm hw2_0)
    have hw12_pos : 0 < w₁ + w₂ := by linarith
    have hw12_lt1 : w₁ + w₂ < 1 := by linarith
    have hx_ne_O : x ≠ O := by
      intro hxO
      have h0' : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • poly i +
          (w₂ / (w₁ + w₂)) • poly (finRotate n i) - O) = 0 := by
        rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12_pos.ne',
          mul_div_cancel₀ _ hw12_pos.ne']
        have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
        have hlin_O : w₁ • poly i + w₂ • poly (finRotate n i) - (w₁ + w₂) • O = x - O := by
          rw [hx_eq, hw0_eq]
          module
        rw [hlin_O, hxO, sub_self]
      have hz_eq_O : (w₁ / (w₁ + w₂)) • poly i + (w₂ / (w₁ + w₂)) • poly (finRotate n i) = O :=
        sub_eq_zero.mp ((smul_eq_zero.mp h0').resolve_left hw12_pos.ne')
      have hz_bdry : (w₁ / (w₁ + w₂)) • poly i + (w₂ / (w₁ + w₂)) • poly (finRotate n i) ∈
          poly.boundary ℝ := mem_iUnion.mpr ⟨i, w₂ / (w₁ + w₂),
        ⟨div_nonneg hw₂ hw12_pos.le, div_le_one_of_le₀ (by linarith) hw12_pos.le⟩, by
          rw [AffineMap.lineMap_apply_module, show 1 - w₂ / (w₁ + w₂) = w₁ / (w₁ + w₂) by
            rw [one_sub_div hw12_pos.ne', add_sub_cancel_right]]⟩
      rw [← hconv.frontier_hull_eq_boundary, hz_eq_O] at hz_bdry
      exact hz_bdry.2 hO
    have hu12_pos : 0 < u₁ + u₂ := by
      refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx_ne_O ?_
      have hu1_0 : u₁ = 0 := by linarith
      have hu2_0 : u₂ = 0 := by linarith
      simp [hx_eq', show u₀ = 1 by linarith, hu1_0, hu2_0]
    let t := (w₁ + w₂)⁻¹
    let s := (u₁ + u₂)⁻¹
    let zi := (t * w₁) • poly i + (t * w₂) • poly (finRotate n i)
    let zj := (s * u₁) • poly j + (s * u₂) • poly (finRotate n j)
    have hzi_edge : zi ∈ poly.edgeSet ℝ i :=
      ⟨t * w₂, ⟨by positivity, by dsimp [t]; rw [inv_mul_le_iff₀ hw12_pos]; linarith⟩, by
        rw [AffineMap.lineMap_apply_module]
        have h1 : 1 - t * w₂ = t * w₁ := by
          dsimp [t]; field_simp [hw12_pos.ne']; linarith
        rw [h1]⟩
    have hzj_edge : zj ∈ poly.edgeSet ℝ j :=
      ⟨s * u₂, ⟨by positivity, by dsimp [s]; rw [inv_mul_le_iff₀ hu12_pos]; linarith⟩, by
        rw [AffineMap.lineMap_apply_module]
        have h1 : 1 - s * u₂ = s * u₁ := by
          dsimp [s]; field_simp [hu12_pos.ne']; linarith
        rw [h1]⟩
    have hzi_ray : zi = O + t • (x - O) := by
      have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
      have hx_sub : x - O = w₁ • poly i + w₂ • poly (finRotate n i) - (w₁ + w₂) • O := by
        rw [hx_eq, hw0_eq]
        module
      dsimp [zi, t]
      rw [hx_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ hw12_pos.ne', one_smul]
      module
    have hzj_ray : zj = O + s • (x - O) := by
      have hu0_eq : u₀ = 1 - u₁ - u₂ := by linarith
      have hx_sub : x - O = u₁ • poly j + u₂ • poly (finRotate n j) - (u₁ + u₂) • O := by
        rw [hx_eq', hu0_eq]
        module
      dsimp [zj, s]
      rw [hx_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ hu12_pos.ne', one_smul]
      module
    have hst_eq : s = t := by
      have hnot_lt : ∀ {a b : ℝ} {za zb : E} {ia ib : Fin n},
          0 < a → a < b → za = O + a • (x - O) → zb = O + b • (x - O) →
          za ∈ poly.edgeSet ℝ ia → zb ∈ poly.edgeSet ℝ ib → False := by
        intro a b za zb ia ib ha hab hza hzb hza_e hzb_e
        have hb : 0 < b := ha.trans hab
        have hcomb := (poly.convex_hull ℝ).combo_interior_self_mem_interior hO
          (poly.edgeSet_subset_hull ℝ ib hzb_e) (sub_pos.mpr ((div_lt_one hb).mpr hab))
          (div_pos ha hb).le (sub_add_cancel 1 _)
        have hza_eq : (1 - a / b) • O + (a / b) • zb = za := by
          rw [hzb, hza, smul_add, smul_smul, div_mul_cancel₀ _ hb.ne', sub_smul, one_smul]; abel
        have hbdry : za ∈ poly.boundary ℝ := mem_iUnion.mpr ⟨ia, hza_e⟩
        rw [← hconv.frontier_hull_eq_boundary] at hbdry
        exact hbdry.2 (hza_eq ▸ hcomb)
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact (hnot_lt (inv_pos.mpr hu12_pos) hlt hzj_ray hzi_ray hzj_edge hzi_edge).elim
      · exact heq
      · exact (hnot_lt (inv_pos.mpr hw12_pos) hgt hzi_ray hzj_ray hzi_edge hzj_edge).elim
    have hzi_eq_zj : zi = zj := by rw [hzi_ray, hzj_ray, hst_eq]
    have hinter :=
      hconv.isSimple.eq_vertex_of_mem_edgeSet hij hzi_edge (hzi_eq_zj ▸ hzj_edge)
    have hpi_ne : poly i ≠ poly (finRotate n i) :=
      hconv.isWeaklyPosConvex.hasNondegenerateEdges i
    have hsum1 : t * w₁ + t * w₂ = 1 := by
      dsimp [t]; rw [← mul_add, inv_mul_cancel₀ hw12_pos.ne']
    rcases hinter with ⟨rfl, hzi_end⟩ | ⟨_, hzi_start⟩
    · have hdiff : zi - poly (finRotate n i) = (t * w₁) • (poly i - poly (finRotate n i)) := by
        calc zi - poly (finRotate n i) = zi - (t * w₁ + t * w₂) • poly (finRotate n i) := by
              rw [hsum1, one_smul]
          _ = (t * w₁) • (poly i - poly (finRotate n i)) := by
              dsimp [zi]; rw [add_smul, smul_sub]; abel
      rw [hzi_end, sub_self] at hdiff
      rcases smul_eq_zero.mp hdiff.symm with h0 | h0
      · linarith [mul_pos (inv_pos.mpr hw12_pos) hw₁_pos]
      · exact hpi_ne (sub_eq_zero.mp h0)
    · have hdiff : zi - poly i = (t * w₂) • (poly (finRotate n i) - poly i) := by
        calc zi - poly i = zi - (t * w₁ + t * w₂) • poly i := by rw [hsum1, one_smul]
          _ = (t * w₂) • (poly (finRotate n i) - poly i) := by
              dsimp [zi]; rw [add_smul, smul_sub]; abel
      rw [hzi_start, sub_self] at hdiff
      rcases smul_eq_zero.mp hdiff.symm with h0 | h0
      · linarith [mul_pos (inv_pos.mpr hw12_pos) hw₂_pos]
      · exact hpi_ne (sub_eq_zero.mp h0).symm
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  exacts [volume_affineSpan_pair_eq_zero _ _, volume_affineSpan_pair_eq_zero _ _,
    volume_affineSpan_pair_eq_zero _ _]

private lemma volume_restrict_hull_eq_sum {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O : E}
    (hO : O ∈ interior (poly.hull ℝ)) :
    volume.restrict (poly.hull ℝ) = ∑ i : Fin n, volume.restrict (sectorHull poly O i) := by
  ext A hA
  rw [Measure.restrict_apply hA, hull_eq_iUnion_sectorHull hconv hO, inter_iUnion,
    measure_finset_sum_apply]
  have hbi : (⋃ i : Fin n, A ∩ sectorHull poly O i) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), A ∩ sectorHull poly O i := by simp
  rw [hbi, measure_biUnion_finset₀]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply hA]
  · intro i _ j _ hij
    exact measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
      (volume_inter_sectorHull_eq_zero hconv hO hij)
  · intro i _
    exact (hA.inter
      (Set.toFinite _ |>.isCompact_convexHull ℝ).isClosed.measurableSet).nullMeasurableSet

private lemma map_dir_volume_restrict_sectorHull {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O : E}
    (hO : O ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (volume.restrict (sectorHull poly O i)).map (dir O) =
      ENNReal.ofReal (sideDist o poly O i / 2) •
        ((volume.restrict (Set.Icc 0 (poly.edgeLength i))).map (edgeArcParam poly i)).map
          (dir O) := by
  have hlen : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hO_not : O ∉ poly.edgeSet ℝ i := by
    intro hmem
    have hbdry : O ∈ poly.boundary ℝ := mem_iUnion.mpr ⟨i, hmem⟩
    rw [← hconv.frontier_hull_eq_boundary] at hbdry
    exact hbdry.2 hO
  have hO_null : volume ({O} : Set E) = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (left_mem_affineSpan_pair ℝ O O))
      (volume_affineSpan_pair_eq_zero O O)
  have hdiff_ae : sectorHull poly O i \ {O} =ᵐ[volume] sectorHull poly O i := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
      measure_mono_null (fun x hx ↦ mem_singleton_iff.mpr (by_contra fun h ↦ hx.2 ⟨hx.1, h⟩))
        hO_null⟩
  have hex_bE : ∃ b : OrthonormalBasis (Fin 2) ℝ E, True :=
    ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : Module.finrank ℝ E = 2)), trivial⟩
  let bE : OrthonormalBasis (Fin 2) ℝ E := Classical.choose hex_bE
  let bP : OrthonormalBasis (Fin 2) ℝ (WithLp 2 (ℝ × ℝ)) :=
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × ℝ))).reindex
      (finCongr (by rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod,
        Module.finrank_self]))
  let eLP : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] E := bP.repr.trans bE.repr.symm
  let ψ : (ℝ × ℝ) ≃L[ℝ] E :=
    ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.trans eLP.toLinearEquiv).toContinuousLinearEquiv
  have hψ_mp : MeasurePreserving ψ volume volume :=
    eLP.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (poly.edgeLength i)
  let U : Set E := ψ '' S
  let f : E → E := fun x ↦ sectorParam poly O i (ψ.symm x)
  have hf_img : f '' U = sectorHull poly O i \ {O} := by
    rw [← image_comp, ← image_sectorParam_eq hlen hO_not]; congr 1; ext p; simp [f]
  have hf_inj : Set.InjOn f U := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
    rw [injOn_sectorParam hconv hO i hp₁ hp₂ (by simpa [f] using heq)]
  have hU_meas : MeasurableSet U :=
    ψ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_Ioc.prod measurableSet_Icc)
  have hf_diff : Differentiable ℝ f := by
    have hg : Differentiable ℝ (fun p : ℝ × ℝ ↦
        O + p.1 • ((poly i + (p.2 * (poly.edgeLength i)⁻¹) • poly.edgeVec i) - O)) :=
      (differentiable_const O).add (differentiable_fst.smul
        (((differentiable_const (poly i)).add
          ((differentiable_snd.mul_const (poly.edgeLength i)⁻¹).smul
            (differentiable_const (poly.edgeVec i)))).sub
          (differentiable_const O)))
    exact hg.comp ψ.symm.differentiable
  have hdet : ∀ p : ℝ × ℝ, 0 < p.1 → |(fderiv ℝ f (ψ p)).det| = p.1 * sideDist o poly O i := by
    intro p hp1
    let v₁ : E := ψ (1, 0)
    let v₂ : E := ψ (0, 1)
    have horth : ⟪v₁, v₂⟫ = 0 := by
      change ⟪eLP (WithLp.toLp 2 (1, 0)), eLP (WithLp.toLp 2 (0, 1))⟫ = 0
      rw [eLP.inner_map_map, WithLp.prod_inner_apply]; simp
    have hn1 : ‖v₁‖ = 1 := by
      change ‖eLP (WithLp.toLp 2 (1, 0))‖ = 1
      rw [eLP.norm_map, norm_eq_sqrt_real_inner, WithLp.prod_inner_apply]; simp
    have hn2 : ‖v₂‖ = 1 := by
      change ‖eLP (WithLp.toLp 2 (0, 1))‖ = 1
      rw [eLP.norm_map, norm_eq_sqrt_real_inner, WithLp.prod_inner_apply]; simp
    have harea_v : |o.areaForm v₁ v₂| = 1 := by
      have hlag := o.inner_mul_inner_add_areaForm_mul_areaForm v₁ v₂ v₂
      rw [horth, real_inner_self_eq_norm_sq, hn1, hn2] at hlag
      have hsq : o.areaForm v₁ v₂ ^ 2 = 1 := by linear_combination hlag
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    have hL1 : (fderiv ℝ f (ψ p)) v₁ = edgeArcParam poly i p.2 - O := by
      let g₁ : ℝ → E := fun t ↦ ψ p + t • v₁
      have hg1_0 : g₁ 0 = ψ p := by simp [g₁]
      have h2 : HasDerivAt g₁ v₁ 0 := by
        simpa [g₁] using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add (ψ p)
      have hline : HasDerivAt (f ∘ g₁) ((fderiv ℝ f (ψ p)) v₁) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg1_0 ▸ (hf_diff (ψ p)).hasFDerivAt) h2
      have hline' : HasDerivAt (f ∘ g₁) (edgeArcParam poly i p.2 - O) 0 := by
        have hform : f ∘ g₁ = fun t : ℝ ↦ (O + p.1 • (edgeArcParam poly i p.2 - O)) +
            t • (edgeArcParam poly i p.2 - O) := by
          ext t
          have hg1_eq : g₁ t = ψ (p + t • (1, 0)) := by
            dsimp [g₁, v₁]; rw [← map_smul, ← map_add]; rfl
          simp only [Function.comp_apply, hg1_eq, f, ContinuousLinearEquiv.symm_apply_apply,
            sectorParam, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.snd_add,
            Prod.smul_snd, mul_zero, add_zero, add_smul]
          abel
        rw [hform]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (edgeArcParam poly i p.2 - O)).const_add
          (O + p.1 • (edgeArcParam poly i p.2 - O))
      exact hline.unique hline'
    have hL2 : (fderiv ℝ f (ψ p)) v₂ = (p.1 / poly.edgeLength i) • poly.edgeVec i := by
      let g₂ : ℝ → E := fun t ↦ ψ p + t • v₂
      have hg2_0 : g₂ 0 = ψ p := by simp [g₂]
      have h2 : HasDerivAt g₂ v₂ 0 := by
        simpa [g₂] using ((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add (ψ p)
      have hline : HasDerivAt (f ∘ g₂) ((fderiv ℝ f (ψ p)) v₂) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg2_0 ▸ (hf_diff (ψ p)).hasFDerivAt) h2
      have hline' : HasDerivAt (f ∘ g₂) ((p.1 / poly.edgeLength i) • poly.edgeVec i) 0 := by
        have hform : f ∘ g₂ = fun t : ℝ ↦ (O + p.1 • (edgeArcParam poly i p.2 - O)) +
            t • ((p.1 / poly.edgeLength i) • poly.edgeVec i) := by
          ext t
          have hg2_eq : g₂ t = ψ (p + t • (0, 1)) := by
            dsimp [g₂, v₂]; rw [← map_smul, ← map_add]; rfl
          simp only [Function.comp_apply, hg2_eq, f, ContinuousLinearEquiv.symm_apply_apply,
            sectorParam, edgeArcParam, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
            add_zero, Prod.snd_add, Prod.smul_snd, mul_one, div_eq_inv_mul]
          module
        rw [hform]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          ((p.1 / poly.edgeLength i) • poly.edgeVec i)).const_add
          (O + p.1 • (edgeArcParam poly i p.2 - O))
      exact hline.unique hline'
    have hcomp := o.areaForm_comp_linearMap (fderiv ℝ f (ψ p)).toLinearMap v₁ v₂
    rw [ContinuousLinearMap.coe_coe, hL1, hL2] at hcomp
    have harea_val : o.areaForm (edgeArcParam poly i p.2 - O)
        ((p.1 / poly.edgeLength i) • poly.edgeVec i) = p.1 * sideDist o poly O i := by
      have hsplit : edgeArcParam poly i p.2 - O =
          (p.2 / poly.edgeLength i) • poly.edgeVec i - (O - poly i) := by
        dsimp [edgeArcParam]; abel
      rw [map_smul, smul_eq_mul, o.areaForm_swap, hsplit, map_sub, map_smul,
        o.areaForm_apply_self, smul_zero, zero_sub, neg_neg, sideDist_def, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [harea_val] at hcomp
    have habs : |p.1 * sideDist o poly O i| =
        |(fderiv ℝ f (ψ p)).det * o.areaForm v₁ v₂| := congrArg abs hcomp
    rw [abs_mul, abs_mul, harea_v, mul_one, abs_of_pos hp1,
      abs_of_pos (sideDist_pos hconv hO i)] at habs
    exact habs.symm
  ext A hA
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_dir O) hA, Measure.map_apply (measurable_dir O) hA,
    Measure.map_apply (measurable_edgeArcParam poly i) ((measurable_dir O) hA),
    ← Measure.restrict_congr_set hdiff_ae, ← hf_img,
    Measure.restrict_apply ((measurable_dir O) hA)]
  let B : Set E := U ∩ (dir O ∘ f) ⁻¹' A
  have hB_meas : MeasurableSet B :=
    hU_meas.inter (((measurable_dir O).comp hf_diff.continuous.measurable) hA)
  have hpre_img : dir O ⁻¹' A ∩ f '' U = f '' B := by
    ext z; simp only [B, mem_inter_iff, mem_image, mem_preimage, Function.comp_apply]
    exact ⟨fun ⟨hxA, ⟨x, hxU, hxz⟩⟩ ↦ ⟨x, ⟨hxU, hxz ▸ hxA⟩, hxz⟩,
      fun ⟨x, ⟨hxU, hxA⟩, hxz⟩ ↦ ⟨hxz ▸ hxA, ⟨x, hxU, hxz⟩⟩⟩
  rw [hpre_img, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hB_meas
    (fun x _ ↦ (hf_diff x).hasFDerivAt.hasFDerivWithinAt) (hf_inj.mono inter_subset_left)]
  let J : Set ℝ := Set.Icc (0 : ℝ) (poly.edgeLength i) ∩ (dir O ∘ edgeArcParam poly i) ⁻¹' A
  have hJ_meas : MeasurableSet J :=
    measurableSet_Icc.inter (((measurable_dir O).comp (measurable_edgeArcParam poly i)) hA)
  let B' : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ J
  have hB'_meas : MeasurableSet B' := measurableSet_Ioc.prod hJ_meas
  have hB_eq_ψ : B = ψ '' B' := by
    ext x; simp only [B, B', J, U, S, mem_inter_iff, mem_image, mem_prod, mem_Ioc, mem_Icc,
      mem_preimage, Function.comp_apply]
    have hdir_eq : ∀ p : ℝ × ℝ, 0 < p.1 → dir O (f (ψ p)) = dir O (edgeArcParam poly i p.2) := by
      intro p hp1; simp only [f, ContinuousLinearEquiv.symm_apply_apply, sectorParam]
      simpa [add_sub_cancel] using dir_vadd_smul (O := O) (v := edgeArcParam poly i p.2 - O) hp1
    exact ⟨fun ⟨⟨p, ⟨hp1, hp2⟩, hpx⟩, hpA⟩ ↦ ⟨p, ⟨hp1, hp2, hdir_eq p hp1.1 ▸ (hpx ▸ hpA)⟩, hpx⟩,
      fun ⟨p, ⟨hp1, hp2, hpA⟩, hpx⟩ ↦ ⟨⟨p, ⟨hp1, hp2⟩, hpx⟩, hpx ▸ (hdir_eq p hp1.1 ▸ hpA)⟩⟩
  have hψB'_meas : MeasurableSet (ψ '' B') :=
    ψ.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hB'_meas
  have hind_eq : ∀ p : ℝ × ℝ,
      (ψ '' B').indicator (fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|) (ψ p) =
        B'.indicator (fun q ↦ ENNReal.ofReal |(fderiv ℝ f (ψ q)).det|) p := by
    intro p
    by_cases hp : p ∈ B'
    · rw [indicator_of_mem (mem_image_of_mem _ hp), indicator_of_mem hp]
    · have hnot : ψ p ∉ ψ '' B' := fun ⟨q, hq, hqp⟩ ↦ hp (ψ.injective hqp ▸ hq)
      rw [indicator_of_notMem hnot, indicator_of_notMem hp]
  rw [hB_eq_ψ, ← hψ_mp.map_eq, ← lintegral_indicator hψB'_meas]
  change ∫⁻ a : E,
      (ψ '' B').indicator (fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|) a
        ∂Measure.map ψ.toHomeomorph volume = _
  rw [ψ.toHomeomorph.measurableEmbedding.lintegral_map]
  dsimp only [ContinuousLinearEquiv.coe_toHomeomorph]
  rw [lintegral_congr hind_eq, lintegral_indicator hB'_meas,
    setLIntegral_congr_fun hB'_meas fun p hp ↦ by
      rw [hdet p hp.1.1, ENNReal.ofReal_mul hp.1.1.le]]
  dsimp [B']
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Set.Ioc 0 1) J,
    lintegral_prod_mul ENNReal.measurable_ofReal.aemeasurable aemeasurable_const,
    lintegral_Ioc_zero_one, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply ((measurable_edgeArcParam poly i) ((measurable_dir O) hA)),
    inter_comm]
  have hd_pos : 0 < sideDist o poly O i := sideDist_pos hconv hO i
  change ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (sideDist o poly O i) * volume J) =
    ENNReal.ofReal (sideDist o poly O i / 2) * volume J
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]

/-- **Theorem 2.1 (`\label{thm:transfer}`)**: For a strictly positively convex polygon `poly`
and an interior point `O`, the pushforward of `uniformAreaMeasure poly` under `dir O` equals
the pushforward of `coneMeasure o poly O` under `dir O`. -/
theorem map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    MeasureTheory.Measure.map (dir O) (uniformAreaMeasure poly) =
      MeasureTheory.Measure.map (dir O) (coneMeasure o poly O) := by
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : Module.finrank ℝ E = 2),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hvol_real : volume.real (poly.hull ℝ) = poly.signedArea o :=
    hvol_eq ▸ hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea
  have hvol_pos : 0 < volume.real (poly.hull ℝ) := hvol_real ▸ hconv.signedArea_pos
  have hvol : volume (poly.hull ℝ) = ENNReal.ofReal (volume.real (poly.hull ℝ)) :=
    hvol_real ▸ (hvol_eq ▸ hconv.euclideanHausdorffMeasure_hull_eq_ofReal_signedArea)
  have hmap_sum1 :
      Measure.map (dir O) (∑ i : Fin n, volume.restrict (sectorHull poly O i)) =
        ∑ i : Fin n, Measure.map (dir O) (volume.restrict (sectorHull poly O i)) :=
    Measure.map_finset_sum (measurable_dir O).aemeasurable
  have hmap_sum2 :
      Measure.map (dir O) (coneMeasure o poly O) =
        ∑ i : Fin n, Measure.map (dir O)
          (ENNReal.ofReal (sideDist o poly O i / (2 * volume.real (poly.hull ℝ))) •
            Measure.map (edgeArcParam poly i)
              (volume.restrict (Set.Icc 0 (poly.edgeLength i)))) :=
    Measure.map_finset_sum (measurable_dir O).aemeasurable
  rw [uniformAreaMeasure_def, volume_restrict_hull_eq_sum hconv hO,
    Measure.map_smul, hmap_sum1, hmap_sum2, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul, map_dir_volume_restrict_sectorHull hconv hO i, smul_smul, hvol,
      ← ENNReal.ofReal_inv_of_pos hvol_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)]
    · congr 2; ring
    · exact (measurable_dir O).aemeasurable
  · exact (measurable_dir O).aemeasurable

end TransferTheorem

end Papers.arxiv_2608_27491
