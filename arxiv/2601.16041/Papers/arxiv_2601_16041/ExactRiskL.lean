module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2601_16041.Defs
public import TauCeti.Analysis.SpecialFunctions.OwensT
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2601_16041.OwensT
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.OwensT
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Exact Finite-Noise Risk of the Least Squares Estimator on $\Theta_L$

Complete formalization of Appendix A (`sec:auxresults`, "Risk analysis of $\hat\theta_L$") and
Theorem `thm:hatthetaLExactRisk` of Omar Al-Ghattas, *Risk reversal for least squares estimators
under nested convex constraints* (`arXiv:2601.16041v2`).

## Main declarations

- **Piecewise projection coordinate and 7-region partition**:
  - `Papers.arxiv_2601_16041.projCoordL`: scalar edge coordinate
    `s_c(y) = (y 0 + c * y 1) / (1 + c ^ 2)`.
  - `Papers.arxiv_2601_16041.regionA1`, `regionA2`, `regionA3`, `regionA12`, `regionA13`,
    `regionA23`, `regionPieceL`: the 7 closed planar regions partitioning `ℝ²` according to the
    supporting face of `thetaL c` onto which `y` projects.
  - `Papers.arxiv_2601_16041.convexProj_thetaL_of_mem_thetaL`,
    `convexProj_thetaL_of_mem_regionA1`, `convexProj_thetaL_of_mem_regionA2`,
    `convexProj_thetaL_of_mem_regionA3`, `convexProj_thetaL_of_mem_regionA12`,
    `convexProj_thetaL_of_mem_regionA13`, `convexProj_thetaL_of_mem_regionA23`:
    exact closed-form formula for `Optimization.metricProj (thetaL c) y` on each region.
  - `Papers.arxiv_2601_16041.iUnion_regionPieceL`: the 7 regions cover `EuclideanSpace ℝ (Fin 2)`.
  - `Papers.arxiv_2601_16041.pairwise_aedisjoint_preimage_regionPieceL`: pairwise intersections
    after scaling `z ↦ σ • z` have standard Gaussian measure zero.
- **Region risk functional and decomposition**:
  - `Papers.arxiv_2601_16041.regionRiskL`: region-restricted risk
    `r_σ(v₁; A) = E[‖Π_{Θ_L}(v₁ + σ Z) - v₁‖² 1_{v₁ + σ Z ∈ A}]`.
  - `Papers.arxiv_2601_16041.lseRisk_thetaL_eq_sum_regionRiskL`: additive 7-region risk
    decomposition `lseRisk σ v1 (thetaL c) = ∑ i : Fin 7, regionRiskL c σ (regionPieceL c i)`.
- **Exact closed-form risk integrals on the 7 regions**:
  - `Papers.arxiv_2601_16041.regionRiskL_thetaL`, `regionRiskL_regionA1`,
    `regionRiskL_regionA2`, `regionRiskL_regionA3`, `regionRiskL_regionA12`,
    `regionRiskL_regionA13`, `regionRiskL_regionA23`.
- **Headline exact risk theorem**:
  - `Papers.arxiv_2601_16041.lseRisk_thetaL_exact`: Theorem `thm:hatthetaLExactRisk`.

## Source correspondence

- `risk-reversal-combined.tex` Appendix A (`sec:auxresults`):
  `projCoordL`, `regionA1`, `regionA2`, `regionA3`, `regionA12`, `regionA13`, `regionA23`,
  `convexProj_thetaL_of_mem_*`, `iUnion_regionPieceL`.
- `risk-reversal-combined.tex` Theorem `thm:hatthetaLExactRisk`:
  `regionRiskL`, `lseRisk_thetaL_eq_sum_regionRiskL`, `regionRiskL_thetaL`, `regionRiskL_regionA1`,
  `regionRiskL_regionA2`, `regionRiskL_regionA3`, `regionRiskL_regionA12`,
  `regionRiskL_regionA13`, `regionRiskL_regionA23`, `lseRisk_thetaL_exact`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Function Topology RealInnerProductSpace NNReal

namespace Papers.arxiv_2601_16041

/-! ### 1. Projection coordinate `s_c(y)` and the 7-region partition of `ℝ²` -/

/-- Scalar projection coordinate `s_c(y) = (y 0 + c * y 1) / (1 + c ^ 2)` along the slanted edge
`[v₁, v₂(c)]` of `Θ_L`. -/
def projCoordL (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 0 + c * y 1) / (1 + c ^ 2)

/-- Definitional unfolding of `projCoordL`. -/
theorem projCoordL_def (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    projCoordL c y = (y 0 + c * y 1) / (1 + c ^ 2) := by
  rw [projCoordL]

/-- Homogeneity of `projCoordL` under scalar multiplication. -/
@[simp]
theorem projCoordL_smul (c a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    projCoordL c (a • y) = a * projCoordL c y := by
  simp only [projCoordL_def, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Normal-cone region `A₁ = {y ∈ ℝ² | y 0 ≤ -c * y 1 ∧ y 1 ≤ 0}` projecting to vertex `v₁`. -/
def regionA1 (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ≤ -c * y 1 ∧ y 1 ≤ 0}

/-- Definitional unfolding of `regionA1`. -/
theorem regionA1_def (c : ℝ) :
    regionA1 c = {y | y 0 ≤ -c * y 1 ∧ y 1 ≤ 0} := by
  rw [regionA1]

/-- Membership criterion for `regionA1`. -/
@[simp]
theorem mem_regionA1_iff {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA1 c ↔ y 0 ≤ -c * y 1 ∧ y 1 ≤ 0 := by
  rw [regionA1_def, Set.mem_ofPred_eq]

/-- Normal-cone region `A₂ = {y ∈ ℝ² | c⁻¹ ≤ y 0 ∧ 1 - c⁻¹ * (y 0 - c⁻¹) ≤ y 1}` projecting to
vertex `v₂(c)`. -/
def regionA2 (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | c⁻¹ ≤ y 0 ∧ 1 - c⁻¹ * (y 0 - c⁻¹) ≤ y 1}

/-- Definitional unfolding of `regionA2`. -/
theorem regionA2_def (c : ℝ) :
    regionA2 c = {y | c⁻¹ ≤ y 0 ∧ 1 - c⁻¹ * (y 0 - c⁻¹) ≤ y 1} := by
  rw [regionA2]

/-- Membership criterion for `regionA2`. -/
@[simp]
theorem mem_regionA2_iff {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA2 c ↔ c⁻¹ ≤ y 0 ∧ 1 - c⁻¹ * (y 0 - c⁻¹) ≤ y 1 := by
  rw [regionA2_def, Set.mem_ofPred_eq]

/-- Equivalent characterization of `regionA2 c` using `alphaC c = 1 + c⁻¹ ^ 2`. -/
theorem mem_regionA2_iff_alphaC {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA2 c ↔ c⁻¹ ≤ y 0 ∧ alphaC c - c⁻¹ * y 0 ≤ y 1 := by
  rw [mem_regionA2_iff, alphaC_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Normal-cone region `A₃ = {y ∈ ℝ² | y 0 ≤ 0 ∧ 1 ≤ y 1}` projecting to vertex `v₃`. -/
def regionA3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ≤ 0 ∧ 1 ≤ y 1}

/-- Definitional unfolding of `regionA3`. -/
theorem regionA3_def :
    regionA3 = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 0 ∧ 1 ≤ y 1} := by
  rw [regionA3]

/-- Membership criterion for `regionA3`. -/
@[simp]
theorem mem_regionA3_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA3 ↔ y 0 ≤ 0 ∧ 1 ≤ y 1 := by
  rw [regionA3_def, Set.mem_ofPred_eq]

/-- Edge-projection region `A₁₂ = {y ∈ ℝ² | y 1 ≤ c * y 0 ∧ 0 ≤ s_c(y) ∧ s_c(y) ≤ c⁻¹}`
projecting onto the slanted edge `[v₁, v₂(c)]`. -/
def regionA12 (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 1 ≤ c * y 0 ∧ 0 ≤ projCoordL c y ∧ projCoordL c y ≤ c⁻¹}

/-- Definitional unfolding of `regionA12`. -/
theorem regionA12_def (c : ℝ) :
    regionA12 c = {y | y 1 ≤ c * y 0 ∧ 0 ≤ projCoordL c y ∧ projCoordL c y ≤ c⁻¹} := by
  rw [regionA12]

/-- Membership criterion for `regionA12`. -/
@[simp]
theorem mem_regionA12_iff {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA12 c ↔ y 1 ≤ c * y 0 ∧ 0 ≤ projCoordL c y ∧ projCoordL c y ≤ c⁻¹ := by
  rw [regionA12_def, Set.mem_ofPred_eq]

/-- Edge-projection region `A₁₃ = {y ∈ ℝ² | y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}` projecting onto the
vertical edge `[v₁, v₃]`. -/
def regionA13 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}

/-- Definitional unfolding of `regionA13`. -/
theorem regionA13_def :
    regionA13 = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} := by
  rw [regionA13]

/-- Membership criterion for `regionA13`. -/
@[simp]
theorem mem_regionA13_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA13 ↔ y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 := by
  rw [regionA13_def, Set.mem_ofPred_eq]

/-- Edge-projection region `A₂₃ = {y ∈ ℝ² | 0 ≤ y 0 ∧ y 0 ≤ c⁻¹ ∧ 1 ≤ y 1}` projecting onto the
horizontal top edge `[v₂(c), v₃]`. -/
def regionA23 (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ y 0 ≤ c⁻¹ ∧ 1 ≤ y 1}

/-- Definitional unfolding of `regionA23`. -/
theorem regionA23_def (c : ℝ) :
    regionA23 c = {y | 0 ≤ y 0 ∧ y 0 ≤ c⁻¹ ∧ 1 ≤ y 1} := by
  rw [regionA23]

/-- Membership criterion for `regionA23`. -/
@[simp]
theorem mem_regionA23_iff {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionA23 c ↔ 0 ≤ y 0 ∧ y 0 ≤ c⁻¹ ∧ 1 ≤ y 1 := by
  rw [regionA23_def, Set.mem_ofPred_eq]

/-- Indexed family of the 7 closed regions `Θ_L, A₁, A₂, A₃, A₁₂, A₁₃, A₂₃` partitioning `ℝ²`. -/
def regionPieceL (c : ℝ) : Fin 7 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => thetaL c
  | 1 => regionA1 c
  | 2 => regionA2 c
  | 3 => regionA3
  | 4 => regionA12 c
  | 5 => regionA13
  | 6 => regionA23 c

/-- Piece `0` of `regionPieceL` is `thetaL c`. -/
@[simp] theorem regionPieceL_zero (c : ℝ) : regionPieceL c 0 = thetaL c := by rw [regionPieceL]
/-- Piece `1` of `regionPieceL` is `regionA1 c`. -/
@[simp] theorem regionPieceL_one (c : ℝ) : regionPieceL c 1 = regionA1 c := by rw [regionPieceL]
/-- Piece `2` of `regionPieceL` is `regionA2 c`. -/
@[simp] theorem regionPieceL_two (c : ℝ) : regionPieceL c 2 = regionA2 c := by rw [regionPieceL]
/-- Piece `3` of `regionPieceL` is `regionA3`. -/
@[simp] theorem regionPieceL_three (c : ℝ) : regionPieceL c 3 = regionA3 := by rw [regionPieceL]
/-- Piece `4` of `regionPieceL` is `regionA12 c`. -/
@[simp] theorem regionPieceL_four (c : ℝ) : regionPieceL c 4 = regionA12 c := by rw [regionPieceL]
/-- Piece `5` of `regionPieceL` is `regionA13`. -/
@[simp] theorem regionPieceL_five (c : ℝ) : regionPieceL c 5 = regionA13 := by rw [regionPieceL]
/-- Piece `6` of `regionPieceL` is `regionA23 c`. -/
@[simp] theorem regionPieceL_six (c : ℝ) : regionPieceL c 6 = regionA23 c := by rw [regionPieceL]

/-! ### 2. Closed-form Euclidean projection onto `Θ_L` on each region -/

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_fin2_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma continuous_coord_fin2 (i : Fin 2) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma continuous_projCoordL (c : ℝ) : Continuous (projCoordL c) := by
  have h0 := continuous_coord_fin2 0
  have h1 := continuous_coord_fin2 1
  have heq : projCoordL c = fun y ↦ (y 0 + c * y 1) / (1 + c ^ 2) :=
    funext (projCoordL_def c)
  rw [heq]
  fun_prop

/-- Closedness of each piece in the 7-region partition of `ℝ²`. -/
theorem isClosed_regionPieceL (c : ℝ) (i : Fin 7) : IsClosed (regionPieceL c i) := by
  have h0 := continuous_coord_fin2 0
  have h1 := continuous_coord_fin2 1
  have hs := continuous_projCoordL c
  fin_cases i
  · exact isClosed_thetaL c
  · change IsClosed (regionA1 c); rw [regionA1_def]
    exact (isClosed_le h0 (continuous_const.mul h1)).inter (isClosed_le h1 continuous_const)
  · change IsClosed (regionA2 c); rw [regionA2_def]
    exact (isClosed_le continuous_const h0).inter
      (isClosed_le (continuous_const.sub (continuous_const.mul (h0.sub continuous_const))) h1)
  · change IsClosed regionA3; rw [regionA3_def]
    exact (isClosed_le h0 continuous_const).inter (isClosed_le continuous_const h1)
  · change IsClosed (regionA12 c); rw [regionA12_def]
    exact (isClosed_le h1 (continuous_const.mul h0)).inter
      ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const))
  · change IsClosed regionA13; rw [regionA13_def]
    exact (isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))
  · change IsClosed (regionA23 c); rw [regionA23_def]
    exact (isClosed_le continuous_const h0).inter
      ((isClosed_le h0 continuous_const).inter (isClosed_le continuous_const h1))

/-- On `Θ_L`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `y`. -/
theorem convexProj_thetaL_of_mem_thetaL (c : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ thetaL c) :
    Optimization.metricProj (thetaL c) y = y :=
  Optimization.metricProj_eq_self hy

/-- On `A₁`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `v₁ = (0, 0)`. -/
theorem convexProj_thetaL_of_mem_regionA1 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA1 c) :
    Optimization.metricProj (thetaL c) y = v1 := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨v1_mem_thetaL c, fun z hz ↦ ?_⟩
  rw [mem_thetaL_iff hc] at hz
  rw [mem_regionA1_iff] at hy
  rcases hy with ⟨hy0, hy1⟩
  rcases hz with ⟨hz0, _, _, hcz⟩
  rw [inner_fin2_eq]
  simp only [PiLp.sub_apply, v1_apply, sub_zero]
  have h1 : y 0 * z 0 ≤ (-c * y 1) * z 0 := mul_le_mul_of_nonneg_right hy0 hz0
  have h2 : y 1 * z 1 ≤ y 1 * (c * z 0) := mul_le_mul_of_nonpos_left hcz hy1
  linarith

/-- On `A₂`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `v₂(c) = (1/c, 1)`.
-/
theorem convexProj_thetaL_of_mem_regionA2 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA2 c) :
    Optimization.metricProj (thetaL c) y = v2 c := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨v2_mem_thetaL c, fun z hz ↦ ?_⟩
  rw [mem_thetaL_iff hc] at hz
  rw [mem_regionA2_iff] at hy
  rcases hy with ⟨hy0, hy1⟩
  rcases hz with ⟨_, _, hz1_le, hcz⟩
  rw [inner_fin2_eq]
  simp only [PiLp.sub_apply, v2_apply_zero, v2_apply_one]
  have hz0_le : z 0 ≤ c⁻¹ * z 1 := by
    have h := mul_le_mul_of_nonneg_left hcz (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
  have hsub0 : 0 ≤ y 0 - c⁻¹ := sub_nonneg.mpr hy0
  have hsubz1 : z 1 - 1 ≤ 0 := sub_nonpos.mpr hz1_le
  have hstep1 : (y 0 - c⁻¹) * (z 0 - c⁻¹) ≤ (y 0 - c⁻¹) * (c⁻¹ * (z 1 - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hsub0
  have hstep2 : (y 1 - 1) * (z 1 - 1) ≤ (-c⁻¹ * (y 0 - c⁻¹)) * (z 1 - 1) :=
    mul_le_mul_of_nonpos_right (by linarith) hsubz1
  linarith

/-- On `A₃`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `v₃ = (0, 1)`. -/
theorem convexProj_thetaL_of_mem_regionA3 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA3) :
    Optimization.metricProj (thetaL c) y = v3 := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨v3_mem_thetaL c, fun z hz ↦ ?_⟩
  rw [mem_thetaL_iff hc] at hz
  rw [mem_regionA3_iff] at hy
  rcases hy with ⟨hy0, hy1⟩
  rcases hz with ⟨hz0, _, hz1_le, _⟩
  rw [inner_fin2_eq]
  simp only [PiLp.sub_apply, v3_apply_zero, v3_apply_one, sub_zero]
  nlinarith

/-- On `A₁₂`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals
`(s_c(y), c * s_c(y))`. -/
theorem convexProj_thetaL_of_mem_regionA12 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA12 c) :
    Optimization.metricProj (thetaL c) y =
      fin2OfProd (projCoordL c y, c * projCoordL c y) := by
  symm
  set s := projCoordL c y
  have h1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  rw [mem_regionA12_iff] at hy
  rcases hy with ⟨hy_line, hs0, hsc⟩
  have hcs1 : c * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsc hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_thetaL_iff hc]
    simp only [fin2OfProd_apply_zero, fin2OfProd_apply_one]
    exact ⟨hs0, mul_nonneg hc.le hs0, hcs1, le_rfl⟩
  · rw [mem_thetaL_iff hc] at hz
    rcases hz with ⟨_, _, _, hcz⟩
    rw [inner_fin2_eq]
    simp only [PiLp.sub_apply, fin2OfProd_apply_zero, fin2OfProd_apply_one]
    have hs_eq : s * (1 + c ^ 2) = y 0 + c * y 1 := by
      dsimp [s]
      rw [projCoordL_def]
      exact div_mul_cancel₀ _ h1c.ne'
    have hident :
        (y 0 - s) * (z 0 - s) + (y 1 - c * s) * (z 1 - c * s) =
          ((c * y 0 - y 1) * (c * z 0 - z 1)) / (1 + c ^ 2) := by
      rw [eq_div_iff h1c.ne']
      linear_combination (s * (1 + c ^ 2) - (z 0 + c * z 1)) * hs_eq
    rw [hident]
    refine div_nonpos_of_nonpos_of_nonneg ?_ h1c.le
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- On `A₁₃`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `(0, y 1)`. -/
theorem convexProj_thetaL_of_mem_regionA13 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA13) :
    Optimization.metricProj (thetaL c) y = fin2OfProd (0, y 1) := by
  symm
  rw [mem_regionA13_iff] at hy
  rcases hy with ⟨hy0, hy1_0, hy1_1⟩
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_thetaL_iff hc]
    simp [hy1_0, hy1_1]
  · rw [mem_thetaL_iff hc] at hz
    rcases hz with ⟨hz0, _, _, _⟩
    rw [inner_fin2_eq]
    simp only [PiLp.sub_apply, fin2OfProd_apply_zero, fin2OfProd_apply_one, sub_zero, sub_self,
      zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hy0 hz0

/-- On `A₂₃`, the constrained LSE `Optimization.metricProj (thetaL c) y` equals `(y 0, 1)`. -/
theorem convexProj_thetaL_of_mem_regionA23 {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ regionA23 c) :
    Optimization.metricProj (thetaL c) y = fin2OfProd (y 0, 1) := by
  symm
  rw [mem_regionA23_iff] at hy
  rcases hy with ⟨hy0_0, hy0_c, hy1⟩
  have hcy0 : c * y 0 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hy0_c hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  rw [Optimization.eq_metricProj_iff (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c)]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_thetaL_iff hc]
    simp [hy0_0, hcy0]
  · rw [mem_thetaL_iff hc] at hz
    rcases hz with ⟨_, _, hz1_le, _⟩
    rw [inner_fin2_eq]
    simp only [PiLp.sub_apply, fin2OfProd_apply_zero, fin2OfProd_apply_one, sub_self, zero_mul,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-! ### 3. Coverage and almost-everywhere disjointness of the 7-region partition -/

/-- For `c > 0`, the 7 regions `Θ_L, A₁, A₂, A₃, A₁₂, A₁₃, A₂₃` cover `EuclideanSpace ℝ (Fin 2)`.
-/
theorem iUnion_regionPieceL {c : ℝ} (hc : 0 < c) :
    (⋃ i : Fin 7, regionPieceL c i) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have h1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  by_cases hline : c * y 0 ≤ y 1
  · by_cases hy0 : y 0 ≤ 0
    · by_cases hy1_0 : y 1 ≤ 0
      · refine ⟨1, ?_⟩
        rw [regionPieceL_one, mem_regionA1_iff]
        have hy0' : y 0 ≤ -c * y 1 := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hy1_0, hline]
        exact ⟨hy0', hy1_0⟩
      · by_cases hy1_1 : y 1 ≤ 1
        · refine ⟨5, ?_⟩
          rw [regionPieceL_five, mem_regionA13_iff]
          exact ⟨hy0, by linarith, hy1_1⟩
        · refine ⟨3, ?_⟩
          rw [regionPieceL_three, mem_regionA3_iff]
          exact ⟨hy0, by linarith⟩
    · push Not at hy0
      have hy1_pos : 0 < y 1 := lt_of_lt_of_le (mul_pos hc hy0) hline
      by_cases hy1_1 : y 1 ≤ 1
      · refine ⟨0, ?_⟩
        rw [regionPieceL_zero, mem_thetaL_iff hc]
        exact ⟨hy0.le, hy1_pos.le, hy1_1, hline⟩
      · push Not at hy1_1
        by_cases hy0_c : y 0 ≤ c⁻¹
        · refine ⟨6, ?_⟩
          rw [regionPieceL_six, mem_regionA23_iff]
          exact ⟨hy0.le, hy0_c, hy1_1.le⟩
        · push Not at hy0_c
          refine ⟨2, ?_⟩
          rw [regionPieceL_two, mem_regionA2_iff]
          have hsub : 0 ≤ c⁻¹ * (y 0 - c⁻¹) :=
            mul_nonneg (inv_nonneg.mpr hc.le) (sub_nonneg.mpr hy0_c.le)
          exact ⟨hy0_c.le, by linarith⟩
  · push Not at hline
    by_cases hs0 : projCoordL c y ≤ 0
    · refine ⟨1, ?_⟩
      rw [regionPieceL_one, mem_regionA1_iff]
      have hnum : y 0 + c * y 1 ≤ 0 := by
        rw [projCoordL_def, div_nonpos_iff] at hs0
        rcases hs0 with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
      have hy1_le : y 1 ≤ 0 := by
        have h : y 1 * (1 + c ^ 2) < 0 := by
          calc y 1 * (1 + c ^ 2) = y 1 + c * (c * y 1) := by ring
            _ < c * y 0 + c * (c * y 1) := by nlinarith
            _ = c * (y 0 + c * y 1) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hnum
        nlinarith
      exact ⟨by linarith, hy1_le⟩
    · push Not at hs0
      by_cases hsc : projCoordL c y ≤ c⁻¹
      · refine ⟨4, ?_⟩
        rw [regionPieceL_four, mem_regionA12_iff]
        exact ⟨hline.le, hs0.le, hsc⟩
      · push Not at hsc
        refine ⟨2, ?_⟩
        rw [regionPieceL_two, mem_regionA2_iff]
        have hnum : c⁻¹ * (1 + c ^ 2) < y 0 + c * y 1 := by
          rwa [projCoordL_def, lt_div_iff₀ h1c] at hsc
        have hc_id : c⁻¹ * (1 + c ^ 2) = c⁻¹ + c := by
          field_simp [hc.ne']
        rw [hc_id] at hnum
        have hy1_ge : 1 - c⁻¹ * (y 0 - c⁻¹) ≤ y 1 := by
          have hmul : c⁻¹ - y 0 < c * (y 1 - 1) := by linarith
          have hdiv := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hc)
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hdiv
          have hneg : c⁻¹ * (c⁻¹ - y 0) = -(c⁻¹ * (y 0 - c⁻¹)) := by ring
          linarith
        have hy0_ge : c⁻¹ ≤ y 0 := by
          by_contra hlt
          push Not at hlt
          have hcy0 : c * y 0 < 1 := by
            have h := mul_lt_mul_of_pos_left hlt hc
            rwa [mul_inv_cancel₀ hc.ne'] at h
          have hy1_lt1 : y 1 < 1 := hline.trans hcy0
          have hpos : 0 < c⁻¹ * (c⁻¹ - y 0) :=
            mul_pos (inv_pos.mpr hc) (sub_pos.mpr hlt)
          have hneg : c⁻¹ * (c⁻¹ - y 0) = -(c⁻¹ * (y 0 - c⁻¹)) := by ring
          linarith
        exact ⟨hy0_ge, hy1_ge⟩

/-- Every affine line `{z ∈ ℝ² | a * z 0 + b * z 1 = r}` with `(a, b) ≠ (0, 0)` has standard
Gaussian measure zero. -/
private lemma stdGaussian_affineLine_fin2_eq_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (r : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | a * z 0 + b * z 1 = r} = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := fin2OfProd (a, b)
  have hv_ne : v ≠ 0 := by
    intro hv
    rcases hab with ha | hb
    · exact ha (by simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv)
    · exact hb (by simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hv)
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  let p₀ : EuclideanSpace ℝ (Fin 2) := (r / ‖v‖ ^ 2) • v
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ v)ᗮ
  have hS : S ≠ ⊤ := by
    intro h
    have hvS : v ∈ S := by rw [h]; trivial
    exact hv_ne (inner_self_eq_zero.mp (hvS v (Submodule.mem_span_singleton_self v)))
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' p₀ S
  have hA : A ≠ ⊤ := fun h ↦ hS <| by
    have hdir := congrArg AffineSubspace.direction h
    simpa [A, AffineSubspace.direction_mk', AffineSubspace.direction_top] using hdir
  have hsub : {z : EuclideanSpace ℝ (Fin 2) | a * z 0 + b * z 1 = r} ⊆ (A : Set _) := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    change z ∈ AffineSubspace.mk' p₀ S
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    change z - p₀ ∈ (ℝ ∙ v)ᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨t, rfl⟩
    rw [real_inner_smul_left, inner_sub_right]
    have h1 : ⟪v, z⟫ = r := by
      rw [inner_fin2_eq]
      simpa [v] using hz
    have h2 : ⟪v, p₀⟫ = r := by
      simp only [p₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ r hv_sq
    rw [h1, h2, sub_self, mul_zero]
  refine measure_mono_null hsub ?_
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (Measure.addHaar_affineSubspace volume A hA)

/-- Pairwise intersections of the scaled regions `{z | σ • z ∈ regionPieceL c i}` have standard
Gaussian measure zero for `c > 0` and `σ > 0`. -/
theorem pairwise_aedisjoint_preimage_regionPieceL {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    Pairwise (AEDisjoint (stdGaussian (EuclideanSpace ℝ (Fin 2))) on
      fun i : Fin 7 ↦ (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹' regionPieceL c i) := by
  have h00 : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | 1 * z 0 + 0 * z 1 = 0} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inl one_ne_zero) 0
  have h0c : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | 1 * z 0 + 0 * z 1 = (c * σ)⁻¹} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inl one_ne_zero) (c * σ)⁻¹
  have h10 : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | 0 * z 0 + 1 * z 1 = 0} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inr one_ne_zero) 0
  have h11 : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | 0 * z 0 + 1 * z 1 = σ⁻¹} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inr one_ne_zero) σ⁻¹
  have hslope : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | c * z 0 + (-1) * z 1 = 0} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inl hc.ne') 0
  have hn1 : stdGaussian (EuclideanSpace ℝ (Fin 2)) {z | 1 * z 0 + c * z 1 = 0} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inl one_ne_zero) 0
  have hn2 : stdGaussian (EuclideanSpace ℝ (Fin 2))
      {z | 1 * z 0 + c * z 1 = (1 + c ^ 2) / (c * σ)} = 0 :=
    stdGaussian_affineLine_fin2_eq_zero (Or.inl one_ne_zero) ((1 + c ^ 2) / (c * σ))
  have hbig : stdGaussian (EuclideanSpace ℝ (Fin 2))
      ({z | 1 * z 0 + 0 * z 1 = 0} ∪ {z | 1 * z 0 + 0 * z 1 = (c * σ)⁻¹} ∪
       {z | 0 * z 0 + 1 * z 1 = 0} ∪ {z | 0 * z 0 + 1 * z 1 = σ⁻¹} ∪
       {z | c * z 0 + (-1) * z 1 = 0} ∪ {z | 1 * z 0 + c * z 1 = 0} ∪
       {z | 1 * z 0 + c * z 1 = (1 + c ^ 2) / (c * σ)}) = 0 := by
    repeat rw [measure_union_null_iff]
    exact ⟨⟨⟨⟨⟨⟨h00, h0c⟩, h10⟩, h11⟩, hslope⟩, hn1⟩, hn2⟩
  intro i j hij
  refine measure_mono_null (fun z ⟨hzi, hzj⟩ ↦ ?_) hbig
  simp only [Set.mem_preimage] at hzi hzj
  set y : EuclideanSpace ℝ (Fin 2) := σ • z
  set p : EuclideanSpace ℝ (Fin 2) := Optimization.metricProj (thetaL c) y
  have hy0 : y 0 = σ * z 0 := by simp [y]
  have hy1 : y 1 = σ * z 1 := by simp [y]
  have h1c_pos : (0 : ℝ) < 1 + c ^ 2 := by positivity
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  rcases hnot with ⟨⟨⟨⟨⟨⟨hne00, hne0c⟩, hne10⟩, hne11⟩, hneslope⟩, hnen1⟩, hnen2⟩
  have hy0_ne0 : y 0 ≠ 0 := fun h ↦ hne00 (by nlinarith [hy0])
  have hy0_ne_cinv : y 0 ≠ c⁻¹ := fun h ↦ hne0c <| by
    rw [mul_inv, one_mul, zero_mul, add_zero]
    have : σ * z 0 = c⁻¹ := by linarith [hy0]
    calc z 0 = (σ * z 0) * σ⁻¹ := by field_simp [hσ.ne']
      _ = c⁻¹ * σ⁻¹ := by rw [this]
  have hy1_ne0 : y 1 ≠ 0 := fun h ↦ hne10 (by nlinarith [hy1])
  have hy1_ne1 : y 1 ≠ 1 := fun h ↦ hne11 <| by
    rw [zero_mul, one_mul, zero_add]
    have : σ * z 1 = 1 := by linarith [hy1]
    calc z 1 = (σ * z 1) * σ⁻¹ := by field_simp [hσ.ne']
      _ = σ⁻¹ := by rw [this, one_mul]
  have hslope_ne : c * y 0 ≠ y 1 := fun h ↦ hneslope (by nlinarith [hy0, hy1])
  have hs_ne0 : projCoordL c y ≠ 0 := fun h ↦ hnen1 <| by
    rw [projCoordL_def, div_eq_zero_iff, or_iff_left h1c_pos.ne'] at h
    nlinarith [hy0, hy1]
  have hs_ne_cinv : projCoordL c y ≠ c⁻¹ := fun h ↦ hnen2 <| by
    rw [projCoordL_def, div_eq_iff h1c_pos.ne'] at h
    have hsum : σ * (1 * z 0 + c * z 1) = c⁻¹ * (1 + c ^ 2) := by
      have hlin : σ * (1 * z 0 + c * z 1) = y 0 + c * y 1 := by nlinarith [hy0, hy1]
      linarith
    rw [eq_div_iff (mul_ne_zero hc.ne' hσ.ne')]
    calc (1 * z 0 + c * z 1) * (c * σ) = c * (σ * (1 * z 0 + c * z 1)) := by ring
      _ = c * (c⁻¹ * (1 + c ^ 2)) := by rw [hsum]
      _ = 1 + c ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  -- Under strict off-line conditions, each piece forces a strictly distinct signature on `p`
  have htag : ∀ k : Fin 7, y ∈ regionPieceL c k →
      (k = 0 ∧ p = y ∧ 0 < p 0 ∧ p 1 < 1 ∧ c * p 0 < p 1) ∨
      (k = 1 ∧ p 0 = 0 ∧ p 1 = 0) ∨
      (k = 2 ∧ p 0 = c⁻¹ ∧ p 1 = 1) ∨
      (k = 3 ∧ p 0 = 0 ∧ p 1 = 1) ∨
      (k = 4 ∧ 0 < p 0 ∧ p 1 < 1 ∧ c * p 0 = p 1) ∨
      (k = 5 ∧ p 0 = 0 ∧ 0 < p 1 ∧ p 1 < 1) ∨
      (k = 6 ∧ 0 < p 0 ∧ p 0 < c⁻¹ ∧ p 1 = 1) := by
    intro k hk
    fin_cases k
    · change y ∈ thetaL c at hk
      have hp : p = y := convexProj_thetaL_of_mem_thetaL c hk
      rw [mem_thetaL_iff hc] at hk
      refine Or.inl ⟨rfl, hp, ?_, ?_, ?_⟩
      · rw [hp]; exact lt_of_le_of_ne hk.1 hy0_ne0.symm
      · rw [hp]; exact lt_of_le_of_ne hk.2.2.1 hy1_ne1
      · rw [hp]; exact lt_of_le_of_ne hk.2.2.2 hslope_ne
    · change y ∈ regionA1 c at hk
      have hp : p = v1 := convexProj_thetaL_of_mem_regionA1 hc hk
      exact Or.inr (Or.inl ⟨rfl, by simp [hp], by simp [hp]⟩)
    · change y ∈ regionA2 c at hk
      have hp : p = v2 c := convexProj_thetaL_of_mem_regionA2 hc hk
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hp], by simp [hp]⟩))
    · change y ∈ regionA3 at hk
      have hp : p = v3 := convexProj_thetaL_of_mem_regionA3 hc hk
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hp], by simp [hp]⟩)))
    · change y ∈ regionA12 c at hk
      have hp : p = fin2OfProd (projCoordL c y, c * projCoordL c y) :=
        convexProj_thetaL_of_mem_regionA12 hc hk
      rw [mem_regionA12_iff] at hk
      have hs_pos : 0 < projCoordL c y := lt_of_le_of_ne hk.2.1 hs_ne0.symm
      have hs_lt : projCoordL c y < c⁻¹ := lt_of_le_of_ne hk.2.2 hs_ne_cinv
      have hcs_lt : c * projCoordL c y < 1 := by
        have h := mul_lt_mul_of_pos_left hs_lt hc
        rwa [mul_inv_cancel₀ hc.ne'] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by simpa [hp] using hs_pos, by simpa [hp] using hcs_lt, by simp [hp]⟩))))
    · change y ∈ regionA13 at hk
      have hp : p = fin2OfProd (0, y 1) := convexProj_thetaL_of_mem_regionA13 hc hk
      rw [mem_regionA13_iff] at hk
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by simp [hp], by simpa [hp] using lt_of_le_of_ne hk.2.1 hy1_ne0.symm,
          by simpa [hp] using lt_of_le_of_ne hk.2.2 hy1_ne1⟩)))))
    · change y ∈ regionA23 c at hk
      have hp : p = fin2OfProd (y 0, 1) := convexProj_thetaL_of_mem_regionA23 hc hk
      rw [mem_regionA23_iff] at hk
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, by simpa [hp] using lt_of_le_of_ne hk.1 hy0_ne0.symm,
          by simpa [hp] using lt_of_le_of_ne hk.2.1 hy0_ne_cinv, by simp [hp]⟩)))))
  have hi := htag i hzi
  have hj := htag j hzj
  have cinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  rcases hi with ⟨rfl, _, hp0, hp1, hcp⟩ | ⟨rfl, hp0, hp1⟩ | ⟨rfl, hp0, hp1⟩ |
      ⟨rfl, hp0, hp1⟩ | ⟨rfl, hp0, hp1, hcp⟩ | ⟨rfl, hp0, hp1_0, hp1_1⟩ | ⟨rfl, hp0_0, hp0_c, hp1⟩
  all_goals
    rcases hj with ⟨rfl, _, hq0, hq1, hcq⟩ | ⟨rfl, hq0, hq1⟩ | ⟨rfl, hq0, hq1⟩ |
        ⟨rfl, hq0, hq1⟩ | ⟨rfl, hq0, hq1, hcq⟩ | ⟨rfl, hq0, hq1_0, hq1_1⟩ |
        ⟨rfl, hq0_0, hq0_c, hq1⟩
    all_goals first | exact hij rfl | linarith

/-! ### 4. Region-restricted risk `r_σ(v₁; A)` and the 7-region risk decomposition -/

/-- Region-restricted squared-error risk
`r_σ(v₁; A) = E[‖Π_{Θ_L}(v₁ + σ Z) - v₁‖² 1_{v₁ + σ Z ∈ A}]` from the proof of Theorem
`thm:hatthetaLExactRisk`. -/
def regionRiskL (c σ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ z in (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + σ • z) ⁻¹' A,
    ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2
    ∂(stdGaussian (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `regionRiskL`. -/
theorem regionRiskL_def (c σ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    regionRiskL c σ A =
      ∫ z in (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + σ • z) ⁻¹' A,
        ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  rw [regionRiskL]

private lemma integrable_thetaL_sq_loss (c σ : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2) := by
    have hp := Optimization.continuous_metricProj (thetaL c)
    fun_prop
  have hbdd : Bornology.IsBounded (thetaL c) := (isCompact_thetaL c).isBounded
  refine (integrable_const (Metric.diam (thetaL c) ^ 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem := Optimization.metricProj_mem (nonempty_thetaL c) (isClosed_thetaL c)
    (convex_thetaL c) (v1 + σ • z)
  have hd : ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ≤ Metric.diam (thetaL c) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbdd hmem (v1_mem_thetaL c)
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2

/-- Product-Gaussian integral bridge for `regionRiskL`: since `v₁ = 0`, `regionRiskL c σ A` equals
the 2D standard normal product integral over `{p ∈ ℝ × ℝ | σ • fin2OfProd p ∈ A}`. -/
private lemma regionRiskL_eq_prod_integral (c σ : ℝ) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsClosed A) :
    regionRiskL c σ A =
      ∫ p : ℝ × ℝ in {p | σ • fin2OfProd p ∈ A},
        ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hsmul_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) := by fun_prop
  have hsmul_prod : Continuous (fun p : ℝ × ℝ ↦ σ • fin2OfProd p) :=
    hsmul_cont.comp continuous_fin2OfProd
  have hmeasA : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹' A) :=
    (hA.preimage hsmul_cont).measurableSet
  have hmeasP : MeasurableSet {p : ℝ × ℝ | σ • fin2OfProd p ∈ A} :=
    (hA.preimage hsmul_prod).measurableSet
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖Optimization.metricProj (thetaL c) (σ • z)‖ ^ 2) := by
    have hp := Optimization.continuous_metricProj (thetaL c)
    fun_prop
  rw [regionRiskL_def]
  simp only [v1_def, zero_add, sub_zero]
  rw [← integral_indicator hmeasA,
    integral_stdGaussian_fin2 (hcont.aestronglyMeasurable.indicator hmeasA)]
  have hind : (fun p : ℝ × ℝ ↦
      Set.indicator ((fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹' A)
        (fun z ↦ ‖Optimization.metricProj (thetaL c) (σ • z)‖ ^ 2) (fin2OfProd p)) =
      Set.indicator {p : ℝ × ℝ | σ • fin2OfProd p ∈ A}
        (fun p ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2) := by
    ext p
    by_cases hp : σ • fin2OfProd p ∈ A <;> simp [hp]
  rw [hind, integral_indicator hmeasP]

/-- Exact 7-region decomposition of `lseRisk σ v1 (thetaL c)` for `c > 0` and `σ > 0`. -/
theorem lseRisk_thetaL_eq_sum_regionRiskL {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    lseRisk σ v1 (thetaL c) = ∑ i : Fin 7, regionRiskL c σ (regionPieceL c i) := by
  let t : Fin 7 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + σ • z) ⁻¹' regionPieceL c i
  have ht_eq : ∀ i, t i = (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹' regionPieceL c i := by
    intro i; ext z; simp [t, v1_def]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin 7)), t i) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true, t,
      Set.mem_preimage]
    have hcov := Set.eq_univ_iff_forall.mp (iUnion_regionPieceL hc) (v1 + σ • z)
    rwa [Set.mem_iUnion] at hcov
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin 7)))
      (AEDisjoint (stdGaussian (EuclideanSpace ℝ (Fin 2))) on t) := by
    intro i _ j _ hij
    change AEDisjoint (stdGaussian (EuclideanSpace ℝ (Fin 2))) (t i) (t j)
    rw [ht_eq i, ht_eq j]
    exact pairwise_aedisjoint_preimage_regionPieceL hc hσ hij
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 7)),
      NullMeasurableSet (t i) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    intro i _
    rw [ht_eq i]
    have hsmul_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) := by fun_prop
    exact ((isClosed_regionPieceL c i).preimage hsmul_cont).measurableSet.nullMeasurableSet
  have hf : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2)
      (⋃ i ∈ (Finset.univ : Finset (Fin 7)), t i)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [hunion]
    exact (integrable_thetaL_sq_loss c σ).integrableOn
  have hsplit := TauCeti.MeasureTheory.integral_biUnion_finset₀ Finset.univ hd hm hf
  rw [hunion, MeasureTheory.setIntegral_univ, ← lseRisk_def] at hsplit
  exact hsplit

/-! ### 5. Exact Gaussian risk integrals on the 7 regions -/

private lemma integral_Iic_one_gaussianReal (a : ℝ) :
    ∫ _x : ℝ in Iic a, (1 : ℝ) ∂(gaussianReal 0 1) = cdf (gaussianReal 0 1) a := by
  rw [setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]

private lemma integral_Ici_one_gaussianReal (a : ℝ) :
    ∫ _x : ℝ in Ici a, (1 : ℝ) ∂(gaussianReal 0 1) = cdf (gaussianReal 0 1) (-a) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [integral_Ici_eq_integral_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero a]
  simp

private lemma integral_Icc_one_gaussianReal {b : ℝ} (hb : 0 ≤ b) :
    ∫ _x : ℝ in Icc (0 : ℝ) b, (1 : ℝ) ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) b - 1 / 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one,
    measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hb Ioo_subset_Icc_self Subset.rfl]
  simp [cdf_gaussianReal_self 0 one_ne_zero]

private lemma integral_Icc_sq_gaussianReal {b : ℝ} (hb : 0 ≤ b) :
    ∫ x : ℝ in Icc (0 : ℝ) b, x ^ 2 ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) b - 1 / 2 - b * gaussianPDFReal 0 1 b := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← integral_indicator measurableSet_Icc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Set.indicator (Icc (0 : ℝ) b) (· ^ 2) x) =
      Set.indicator (Icc (0 : ℝ) b) (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [hx, mul_comm]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb, integral_sq_mul_gaussianPDFReal 0 b,
    cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Risk contribution on `A₁`: `r_σ(v₁; A₁) = 0`. -/
theorem regionRiskL_regionA1 {c σ : ℝ} (hc : 0 < c) :
    regionRiskL c σ (regionA1 c) = 0 := by
  rw [regionRiskL_def]
  have hclosed : IsClosed (regionA1 c) := by
    simpa only [regionPieceL_one] using isClosed_regionPieceL c 1
  have hzero : EqOn
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖Optimization.metricProj (thetaL c) (v1 + σ • z) - v1‖ ^ 2)
      (fun _ ↦ 0)
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + σ • z) ⁻¹' regionA1 c) := by
    intro z hz
    dsimp only
    rw [convexProj_thetaL_of_mem_regionA1 hc hz, sub_self, norm_zero, sq, mul_zero]
  rw [setIntegral_congr_fun (hclosed.preimage (by fun_prop)).measurableSet hzero,
    integral_zero]

/-- Risk contribution on `A₃`: `r_σ(v₁; A₃) = (1 / 2) * Φ(-σ⁻¹)`. -/
theorem regionRiskL_regionA3 {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ regionA3 = (1 / 2) * cdf (gaussianReal 0 1) (-σ⁻¹) := by
  have hclosed : IsClosed regionA3 := by
    simpa only [regionPieceL_three] using isClosed_regionPieceL c 3
  rw [regionRiskL_eq_prod_integral c σ hclosed]
  have hset : {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA3} = Iic (0 : ℝ) ×ˢ Ici σ⁻¹ := by
    ext ⟨z1, z2⟩
    simp only [Set.mem_ofPred_eq, mem_regionA3_iff, PiLp.smul_apply, smul_eq_mul,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, Set.mem_prod, Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith, ?_⟩
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_one] at this
    · rintro ⟨h1, h2⟩
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hσ.le h1, ?_⟩
      have := mul_le_mul_of_nonneg_left h2 hσ.le
      rwa [mul_inv_cancel₀ hσ.ne'] at this
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun _ : ℝ × ℝ ↦ (1 : ℝ) * (1 : ℝ))
      {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA3} := by
    intro p hp
    dsimp only
    rw [convexProj_thetaL_of_mem_regionA3 hc hp, norm_v3_sq, mul_one]
  rw [setIntegral_congr_fun (by rw [hset]; exact measurableSet_Iic.prod measurableSet_Ici) hcongr,
    hset, setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_Iic_one_gaussianReal 0, integral_Ici_one_gaussianReal σ⁻¹,
    cdf_gaussianReal_self 0 one_ne_zero]

/-- Risk contribution on `A₁₃`:
`r_σ(v₁; A₁₃) = (σ ^ 2 / 2) * (Φ(σ⁻¹) - σ⁻¹ * φ(σ⁻¹) - 1 / 2)`. -/
theorem regionRiskL_regionA13 {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ regionA13 =
      (σ ^ 2 / 2) *
        (cdf (gaussianReal 0 1) σ⁻¹ - σ⁻¹ * gaussianPDFReal 0 1 σ⁻¹ - 1 / 2) := by
  have hclosed : IsClosed regionA13 := by
    simpa only [regionPieceL_five] using isClosed_regionPieceL c 5
  rw [regionRiskL_eq_prod_integral c σ hclosed]
  have hset : {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA13} =
      Iic (0 : ℝ) ×ˢ Icc (0 : ℝ) σ⁻¹ := by
    ext ⟨z1, z2⟩
    simp only [Set.mem_ofPred_eq, mem_regionA13_iff, PiLp.smul_apply, smul_eq_mul,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h20, h21⟩
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have := mul_le_mul_of_nonneg_left h21 (inv_nonneg.mpr hσ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_one] at this
    · rintro ⟨h1, h20, h21⟩
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hσ.le h1, mul_nonneg hσ.le h20, ?_⟩
      have := mul_le_mul_of_nonneg_left h21 hσ.le
      rwa [mul_inv_cancel₀ hσ.ne'] at this
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun p : ℝ × ℝ ↦ (1 : ℝ) * (σ ^ 2 * p.2 ^ 2))
      {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA13} := by
    intro p hp
    dsimp only
    rw [convexProj_thetaL_of_mem_regionA13 hc hp, norm_fin2_sq_eq]
    simp only [fin2OfProd_apply_zero, fin2OfProd_apply_one, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (by rw [hset]; exact measurableSet_Iic.prod measurableSet_Icc) hcongr,
    hset, setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun z2 : ℝ ↦ σ ^ 2 * z2 ^ 2),
    integral_Iic_one_gaussianReal 0, cdf_gaussianReal_self 0 one_ne_zero, integral_const_mul,
    integral_Icc_sq_gaussianReal (inv_nonneg.mpr hσ.le)]
  ring

/-- Risk contribution on `A₂₃`:
`r_σ(v₁; A₂₃) = Φ(-σ⁻¹) * ((1 + σ ^ 2) * (Φ((c * σ)⁻¹) - 1 / 2) - (σ / c) * φ((c * σ)⁻¹))`. -/
theorem regionRiskL_regionA23 {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ (regionA23 c) =
      cdf (gaussianReal 0 1) (-σ⁻¹) *
        ((1 + σ ^ 2) * (cdf (gaussianReal 0 1) (c * σ)⁻¹ - 1 / 2) -
          (σ / c) * gaussianPDFReal 0 1 (c * σ)⁻¹) := by
  have hclosed : IsClosed (regionA23 c) := by
    simpa only [regionPieceL_six] using isClosed_regionPieceL c 6
  rw [regionRiskL_eq_prod_integral c σ hclosed]
  have hcσ_nonneg : 0 ≤ (c * σ)⁻¹ := inv_nonneg.mpr (mul_pos hc hσ).le
  have hset : {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA23 c} =
      Icc (0 : ℝ) (c * σ)⁻¹ ×ˢ Ici σ⁻¹ := by
    ext ⟨z1, z2⟩
    simp only [Set.mem_ofPred_eq, mem_regionA23_iff, PiLp.smul_apply, smul_eq_mul,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, Set.mem_prod, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro ⟨h10, h1c, h2⟩
      refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · rw [mul_inv]
        have := mul_le_mul_of_nonneg_left h1c (inv_nonneg.mpr hσ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at this
        linarith
      · have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_one] at this
    · rintro ⟨⟨h10, h1c⟩, h2⟩
      refine ⟨mul_nonneg hσ.le h10, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left h1c hσ.le
        have hinv : σ * (c * σ)⁻¹ = c⁻¹ := by field_simp [hc.ne', hσ.ne']
        rwa [hinv] at this
      · have := mul_le_mul_of_nonneg_left h2 hσ.le
        rwa [mul_inv_cancel₀ hσ.ne'] at this
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun p : ℝ × ℝ ↦ (1 + σ ^ 2 * p.1 ^ 2) * (1 : ℝ))
      {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA23 c} := by
    intro p hp
    dsimp only
    rw [convexProj_thetaL_of_mem_regionA23 hc hp, norm_fin2_sq_eq]
    simp only [fin2OfProd_apply_zero, fin2OfProd_apply_one, PiLp.smul_apply, smul_eq_mul]
    ring
  have hint_sq : IntegrableOn (fun z1 : ℝ ↦ σ ^ 2 * z1 ^ 2)
      (Icc (0 : ℝ) (c * σ)⁻¹) (gaussianReal 0 1) := by
    have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
    have hsq : Integrable (fun z1 : ℝ ↦ z1 ^ 2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow'
    exact (hsq.const_mul (σ ^ 2)).integrableOn
  rw [setIntegral_congr_fun (by rw [hset]; exact measurableSet_Icc.prod measurableSet_Ici) hcongr,
    hset, setIntegral_prod_mul (fun z1 : ℝ ↦ 1 + σ ^ 2 * z1 ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_Ici_one_gaussianReal σ⁻¹,
    integral_add (integrable_const (1 : ℝ)).integrableOn hint_sq,
    integral_Icc_one_gaussianReal hcσ_nonneg, integral_const_mul,
    integral_Icc_sq_gaussianReal hcσ_nonneg]
  have hsc : σ ^ 2 * (c * σ)⁻¹ = σ / c := by field_simp [hc.ne', hσ.ne']
  linear_combination
    -cdf (gaussianReal 0 1) (-σ⁻¹) * gaussianPDFReal 0 1 (c * σ)⁻¹ * hsc

/-- Risk contribution on `A₁₂`: via the orthogonal reflection `X = (Z₁ + c Z₂) / √(1 + c²)`,
`W = (c Z₁ - Z₂) / √(1 + c²)` preserving `(gaussianReal 0 1).prod (gaussianReal 0 1)`,
`r_σ(v₁; A₁₂) = (σ ^ 2 / 2) * (Φ(√(alphaC c) / σ) - (√(alphaC c) / σ) * φ(√(alphaC c) / σ) - 1/2)`.
-/
theorem regionRiskL_regionA12 {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ (regionA12 c) =
      (σ ^ 2 / 2) *
        (cdf (gaussianReal 0 1) (Real.sqrt (alphaC c) / σ) -
          (Real.sqrt (alphaC c) / σ) *
            gaussianPDFReal 0 1 (Real.sqrt (alphaC c) / σ) - 1 / 2) := by
  have hclosed : IsClosed (regionA12 c) := by
    simpa only [regionPieceL_four] using isClosed_regionPieceL c 4
  rw [regionRiskL_eq_prod_integral c σ hclosed]
  set r : ℝ := Real.sqrt (1 + c ^ 2)
  have h1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1c
  have hr_sq : r ^ 2 = 1 + c ^ 2 := Real.sq_sqrt h1c.le
  have halpha_r : Real.sqrt (alphaC c) = r / c := by
    have h_eq : alphaC c = (1 + c ^ 2) / c ^ 2 := by
      rw [alphaC_def]
      field_simp [hc.ne']
      ring
    rw [h_eq, Real.sqrt_div h1c.le, Real.sqrt_sq hc.le]
  let θ : ℝ := Real.arctan c
  have hcos : Real.cos θ = 1 / r := Real.cos_arctan c
  have hsin : Real.sin θ = c / r := Real.sin_arctan c
  let T : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (Real.cos θ * p.1 + Real.sin θ * p.2, Real.sin θ * p.1 - Real.cos θ * p.2)
  have hmp : MeasurePreserving T
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    measurePreserving_reflection_gaussianReal θ
  have hT_invol : ∀ p : ℝ × ℝ, T (T p) = p := by
    rintro ⟨u, v⟩
    have hsc := Real.sin_sq_add_cos_sq θ
    refine Prod.ext ?_ ?_
    · dsimp [T]; linear_combination u * hsc
    · dsimp [T]; linear_combination v * hsc
  let Tequiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := T
      invFun := T
      left_inv := hT_invol
      right_inv := hT_invol
      measurable_toFun := by dsimp [T]; fun_prop
      measurable_invFun := by dsimp [T]; fun_prop }
  set m : ℝ := Real.sqrt (alphaC c) / σ
  have hm_nonneg : 0 ≤ m := div_nonneg (Real.sqrt_nonneg _) hσ.le
  let Rect : Set (ℝ × ℝ) := Icc (0 : ℝ) m ×ˢ Ici (0 : ℝ)
  have hmeasRect : MeasurableSet Rect := measurableSet_Icc.prod measurableSet_Ici
  have hT_meas : Measurable T := by dsimp [T]; fun_prop
  have hT1 : ∀ p : ℝ × ℝ, (T p).1 = (p.1 + c * p.2) / r := by
    intro p; dsimp [T]; rw [hcos, hsin]; ring
  have hT2 : ∀ p : ℝ × ℝ, (T p).2 = (c * p.1 - p.2) / r := by
    intro p; dsimp [T]; rw [hcos, hsin]; ring
  have hDom_eq : {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA12 c} = T ⁻¹' Rect := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_preimage, mem_regionA12_iff, projCoordL_smul, projCoordL_def]
    simp only [Rect, Set.mem_prod, Set.mem_Icc, Set.mem_Ici, fin2OfProd_apply_zero,
      fin2OfProd_apply_one, PiLp.smul_apply, smul_eq_mul, hT1 p, hT2 p]
    have hm_eq : m = r / (c * σ) := by
      dsimp [m]; rw [halpha_r, div_div]
    rw [hm_eq]
    constructor
    · rintro ⟨hline, hs0, hsc⟩
      have hcz : p.2 ≤ c * p.1 := by nlinarith
      have h0 : 0 ≤ (p.1 + c * p.2) / (1 + c ^ 2) :=
        nonneg_of_mul_nonneg_right hs0 hσ
      have hnum0 : 0 ≤ p.1 + c * p.2 := by
        have := mul_nonneg h0 h1c.le
        rwa [div_mul_cancel₀ _ h1c.ne'] at this
      have hnumc : (p.1 + c * p.2) * (c * σ) ≤ 1 + c ^ 2 := by
        have h1 : σ * ((p.1 + c * p.2) / (1 + c ^ 2)) * c ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hsc hc.le
          rwa [inv_mul_cancel₀ hc.ne'] at this
        have h2 := mul_le_mul_of_nonneg_right h1 h1c.le
        have h3 : σ * ((p.1 + c * p.2) / (1 + c ^ 2)) * c * (1 + c ^ 2) =
            (p.1 + c * p.2) * (c * σ) := by
          field_simp [h1c.ne']
        linarith
      refine ⟨⟨div_nonneg hnum0 hr_pos.le, ?_⟩, div_nonneg (by linarith) hr_pos.le⟩
      rw [div_le_div_iff₀ hr_pos (mul_pos hc hσ)]
      calc (p.1 + c * p.2) * (c * σ) ≤ 1 + c ^ 2 := hnumc
        _ = r * r := by rw [← sq, hr_sq]
    · rintro ⟨⟨hx0, hxm⟩, hw0⟩
      have hcz : p.2 ≤ c * p.1 := by
        have := mul_nonneg hw0 hr_pos.le
        rw [div_mul_cancel₀ _ hr_pos.ne'] at this
        linarith
      have hnum0 : 0 ≤ p.1 + c * p.2 := by
        have := mul_nonneg hx0 hr_pos.le
        rwa [div_mul_cancel₀ _ hr_pos.ne'] at this
      have hnumc : (p.1 + c * p.2) * (c * σ) ≤ 1 + c ^ 2 := by
        rw [div_le_div_iff₀ hr_pos (mul_pos hc hσ)] at hxm
        nlinarith [hr_sq]
      refine ⟨by nlinarith, mul_nonneg hσ.le (div_nonneg hnum0 h1c.le), ?_⟩
      have hdiv : σ * ((p.1 + c * p.2) / (1 + c ^ 2)) =
          ((p.1 + c * p.2) * (c * σ)) / (c * (1 + c ^ 2)) := by
        field_simp [hc.ne', h1c.ne']
      rw [hdiv, div_le_iff₀ (mul_pos hc h1c)]
      calc (p.1 + c * p.2) * (c * σ) ≤ 1 + c ^ 2 := hnumc
        _ = c⁻¹ * (c * (1 + c ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun p : ℝ × ℝ ↦ σ ^ 2 * (T p).1 ^ 2)
      (T ⁻¹' Rect) := by
    intro p hp
    dsimp only
    have hpA : σ • fin2OfProd p ∈ regionA12 c := by
      have : p ∈ {q : ℝ × ℝ | σ • fin2OfProd q ∈ regionA12 c} := by rwa [hDom_eq]
      exact this
    rw [convexProj_thetaL_of_mem_regionA12 hc hpA, norm_fin2_sq_eq]
    rw [fin2OfProd_apply_zero, fin2OfProd_apply_one, projCoordL_smul, projCoordL_def,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, hT1 p, div_pow ((p.1 + c * p.2)) r, hr_sq]
    field_simp [h1c.ne']
  rw [hDom_eq, setIntegral_congr_fun (hmeasRect.preimage hT_meas) hcongr,
    ← integral_indicator (hmeasRect.preimage hT_meas)]
  have hind : Set.indicator (T ⁻¹' Rect) (fun p : ℝ × ℝ ↦ σ ^ 2 * (T p).1 ^ 2) =
      fun p : ℝ × ℝ ↦
        Set.indicator Rect (fun q : ℝ × ℝ ↦ (σ ^ 2 * q.1 ^ 2) * (1 : ℝ)) (Tequiv p) := by
    ext p
    change Set.indicator (T ⁻¹' Rect) (fun p : ℝ × ℝ ↦ σ ^ 2 * (T p).1 ^ 2) p =
      Set.indicator Rect (fun q : ℝ × ℝ ↦ (σ ^ 2 * q.1 ^ 2) * (1 : ℝ)) (T p)
    by_cases hp : T p ∈ Rect <;> simp [hp]
  have hmp' : MeasurePreserving Tequiv
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hmp
  rw [hind, MeasurePreserving.integral_comp' hmp', integral_indicator hmeasRect,
    setIntegral_prod_mul (fun x : ℝ ↦ σ ^ 2 * x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_Ici_one_gaussianReal 0, neg_zero, cdf_gaussianReal_self 0 one_ne_zero,
    integral_const_mul, integral_Icc_sq_gaussianReal hm_nonneg]
  dsimp [m]
  ring

/-- Risk contribution on `A₂`:
`r_σ(v₁; A₂) = alphaC c * (Φ(-(c*σ)⁻¹) * Φ(-√(alphaC c)/σ) + T((c*σ)⁻¹, √(c²+1)) +
  T(√(alphaC c)/σ, (√(c²+1))⁻¹) - T((c*σ)⁻¹, c))`. -/
theorem regionRiskL_regionA2 {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ (regionA2 c) =
      alphaC c *
        (cdf (gaussianReal 0 1) (-(c * σ)⁻¹) *
            cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) / σ)) +
          Real.owensT (c * σ)⁻¹ (Real.sqrt (c ^ 2 + 1)) +
          Real.owensT (Real.sqrt (alphaC c) / σ) (Real.sqrt (c ^ 2 + 1))⁻¹ -
          Real.owensT (c * σ)⁻¹ c) := by
  have hclosed : IsClosed (regionA2 c) := by
    simpa only [regionPieceL_two] using isClosed_regionPieceL c 2
  rw [regionRiskL_eq_prod_integral c σ hclosed]
  set m : ℝ := (c * σ)⁻¹
  set a : ℝ := alphaC c / σ
  set b : ℝ := -c⁻¹
  have hm_pos : 0 < m := inv_pos.mpr (mul_pos hc hσ)
  have ha_pos : 0 < a := div_pos (alphaC_pos c) hσ
  let D : Set (ℝ × ℝ) := {p | m ≤ p.1 ∧ a + b * p.1 ≤ p.2}
  have hmeasD : MeasurableSet D :=
    (isClosed_le continuous_const continuous_fst |>.inter
      (isClosed_le (continuous_const.add (continuous_const.mul continuous_fst))
        continuous_snd)).measurableSet
  have hDom_eq : {p : ℝ × ℝ | σ • fin2OfProd p ∈ regionA2 c} = D := by
    ext ⟨z1, z2⟩
    simp only [Set.mem_ofPred_eq, mem_regionA2_iff_alphaC, PiLp.smul_apply, smul_eq_mul,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, D, m, a, b]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at h
        rwa [mul_inv, mul_comm c⁻¹ σ⁻¹]
      · have h := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
        have hrhs : σ⁻¹ * (σ * z2) = z2 := by field_simp [hσ.ne']
        have hlin : σ⁻¹ * (alphaC c - c⁻¹ * (σ * z1)) = alphaC c / σ + -c⁻¹ * z1 := by
          field_simp [hσ.ne']
          ring
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left h1 hσ.le
        have hinv : σ * (c * σ)⁻¹ = c⁻¹ := by field_simp [hc.ne', hσ.ne']
        rwa [hinv] at h
      · have h := mul_le_mul_of_nonneg_left h2 hσ.le
        have hlin : σ * (alphaC c / σ + -c⁻¹ * z1) = alphaC c - c⁻¹ * (σ * z1) := by
          field_simp [hσ.ne']
          ring
        linarith
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun _ : ℝ × ℝ ↦ alphaC c)
      D := by
    intro p hp
    dsimp only
    have hpA : σ • fin2OfProd p ∈ regionA2 c := by
      have : p ∈ {q : ℝ × ℝ | σ • fin2OfProd q ∈ regionA2 c} := by rwa [hDom_eq]
      exact this
    rw [convexProj_thetaL_of_mem_regionA2 hc hpA, norm_v2_sq]
  rw [hDom_eq, setIntegral_congr_fun hmeasD hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← integral_indicator_one hmeasD]
  have hintD : Integrable (Set.indicator D (1 : ℝ × ℝ → ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).indicator hmeasD
  rw [integral_prod _ hintD]
  have hslice : ∀ z1 : ℝ,
      (∫ z2 : ℝ, Set.indicator D (1 : ℝ × ℝ → ℝ) (z1, z2) ∂(gaussianReal 0 1)) =
        Set.indicator (Ici m)
          (fun x : ℝ ↦ 1 - cdf (gaussianReal 0 1) (a + b * x)) z1 := by
    intro z1
    by_cases hz1 : m ≤ z1
    · have hind2 : (fun z2 : ℝ ↦ Set.indicator D (1 : ℝ × ℝ → ℝ) (z1, z2)) =
          Set.indicator (Ici (a + b * z1)) (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext z2
        by_cases hz2 : a + b * z1 ≤ z2 <;> simp [D, hz1, hz2]
      rw [hind2, integral_indicator measurableSet_Ici, integral_Ici_one_gaussianReal,
        cdf_gaussianReal_zero_one_neg, Set.indicator_of_mem hz1]
    · have hind2 : (fun z2 : ℝ ↦ Set.indicator D (1 : ℝ × ℝ → ℝ) (z1, z2)) = 0 := by
        ext z2; simp [D, hz1]
      rw [hind2, Pi.zero_def, integral_zero, Set.indicator_of_notMem hz1]
  simp_rw [hslice]
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hint_cdf : IntegrableOn (fun x : ℝ ↦ cdf (gaussianReal 0 1) (a + b * x))
      (Ici m) (gaussianReal 0 1) := by
    refine ((integrable_const (1 : ℝ)).mono' ?_ ?_).integrableOn
    · exact (hcdf_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))
        |>.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [integral_indicator measurableSet_Ici,
    integral_sub (integrable_const (1 : ℝ)).integrableOn hint_cdf,
    integral_Ici_one_gaussianReal m]
  have hdens : ∫ x : ℝ in Ici m, cdf (gaussianReal 0 1) (a + b * x) ∂(gaussianReal 0 1) =
      ∫ x : ℝ in Ioi m, gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) (a + b * x) := by
    rw [← integral_indicator measurableSet_Ici,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hind3 : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        Set.indicator (Ici m) (fun z ↦ cdf (gaussianReal 0 1) (a + b * z)) x) =
        Set.indicator (Ici m)
          (fun x : ℝ ↦ gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) (a + b * x)) := by
      ext x
      by_cases hx : x ∈ Ici m <;> simp [hx]
    rw [hind3, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  rw [hdens, integral_Ioi_gaussianPDFReal_mul_cdf_affine ha_pos hm_pos b]
  have h1b2 : 1 + b ^ 2 = alphaC c := by
    simp only [b, alphaC_def]; ring
  have hr_eq : a / Real.sqrt (1 + b ^ 2) = Real.sqrt (alphaC c) / σ := by
    rw [h1b2]
    dsimp [a]
    rw [div_right_comm, Real.div_sqrt]
  have hc_alpha : c * Real.sqrt (alphaC c) = Real.sqrt (c ^ 2 + 1) := by
    have h1 : alphaC c = (c ^ 2 + 1) / c ^ 2 := by
      rw [alphaC_def]; field_simp [hc.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
    field_simp [hc.ne']
  have hrm : (Real.sqrt (alphaC c) / σ) / m = Real.sqrt (c ^ 2 + 1) := by
    dsimp [m]
    calc (Real.sqrt (alphaC c) / σ) / (c * σ)⁻¹
        = (Real.sqrt (alphaC c) / σ) * (c * σ) := div_inv_eq_mul _ _
      _ = c * Real.sqrt (alphaC c) := by field_simp [hσ.ne']
      _ = Real.sqrt (c ^ 2 + 1) := hc_alpha
  have hmr : m / (Real.sqrt (alphaC c) / σ) = (Real.sqrt (c ^ 2 + 1))⁻¹ := by
    rw [← inv_div, hrm]
  have hamb : a / m + b = c := by
    dsimp [a, m, b]
    rw [alphaC_def]
    field_simp [hc.ne', hσ.ne']
    ring
  have hzero : b + m / a * (1 + b ^ 2) = 0 := by
    rw [h1b2]
    dsimp [a, m, b]
    have ha_ne : alphaC c ≠ 0 := (alphaC_pos c).ne'
    field_simp [hc.ne', hσ.ne', ha_ne]
    ring
  rw [hr_eq, hrm, hmr, hamb, hzero, Real.owensT_zero_right,
    cdf_gaussianReal_zero_one_neg (Real.sqrt (alphaC c) / σ)]
  dsimp [m]
  ring

/-- Risk contribution on `Θ_L`:
`r_σ(v₁; Θ_L) = σ ^ 2 * (σ⁻¹ * φ(σ⁻¹) * (1 / 2 - Φ((c * σ)⁻¹)) - 2 * T(σ⁻¹, c⁻¹) +
  arctan(c⁻¹) / π)`. -/
theorem regionRiskL_thetaL {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    regionRiskL c σ (thetaL c) =
      σ ^ 2 *
        (σ⁻¹ * gaussianPDFReal 0 1 σ⁻¹ *
            (1 / 2 - cdf (gaussianReal 0 1) (c * σ)⁻¹) -
          2 * Real.owensT σ⁻¹ c⁻¹ + Real.arctan c⁻¹ / Real.pi) := by
  rw [regionRiskL_eq_prod_integral c σ (isClosed_thetaL c)]
  let D : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ σ⁻¹ ∧ 0 ≤ p.1 ∧ p.1 ≤ c⁻¹ * p.2}
  have hmeasD : MeasurableSet D :=
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst (continuous_const.mul continuous_snd))))).measurableSet
  have hDom_eq : {p : ℝ × ℝ | σ • fin2OfProd p ∈ thetaL c} = D := by
    ext ⟨z1, z2⟩
    simp only [Set.mem_ofPred_eq, mem_thetaL_iff hc, PiLp.smul_apply, smul_eq_mul,
      fin2OfProd_apply_zero, fin2OfProd_apply_one, D]
    constructor
    · rintro ⟨hz10, hz20, hz21, hslope⟩
      refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩
      · have h := mul_le_mul_of_nonneg_left hz21 (inv_nonneg.mpr hσ.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_one] at h
      · have h1 : c * z1 ≤ z2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    · rintro ⟨hz20, hz21, hz10, hslope⟩
      refine ⟨mul_nonneg hσ.le hz10, mul_nonneg hσ.le hz20, ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left hz21 hσ.le
        rwa [mul_inv_cancel₀ hσ.ne'] at h
      · have h1 := mul_le_mul_of_nonneg_left hslope hc.le
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
        nlinarith
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ‖Optimization.metricProj (thetaL c) (σ • fin2OfProd p)‖ ^ 2)
      (fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2))
      D := by
    intro p hp
    dsimp only
    have hpT : σ • fin2OfProd p ∈ thetaL c := by
      have : p ∈ {q : ℝ × ℝ | σ • fin2OfProd q ∈ thetaL c} := by rwa [hDom_eq]
      exact this
    rw [convexProj_thetaL_of_mem_thetaL c hpT, norm_fin2_sq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, fin2OfProd_apply_zero, fin2OfProd_apply_one]
    ring
  rw [hDom_eq, setIntegral_congr_fun hmeasD hcongr, ← integral_indicator hmeasD]
  have hint : Integrable (Set.indicator D (fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    let B : ℝ := σ ^ 2 * ((c⁻¹ * σ⁻¹) ^ 2 + σ⁻¹ ^ 2)
    refine (integrable_const B).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2))
        |>.aestronglyMeasurable).indicator hmeasD
    · filter_upwards with p
      by_cases hp : p ∈ D
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (by positivity)]
        rcases hp with ⟨hp20, hp21, hp10, hp12⟩
        have hp1_le : p.1 ≤ c⁻¹ * σ⁻¹ :=
          hp12.trans (mul_le_mul_of_nonneg_left hp21 (inv_nonneg.mpr hc.le))
        have hsq1 : p.1 ^ 2 ≤ (c⁻¹ * σ⁻¹) ^ 2 := sq_le_sq' (by nlinarith) hp1_le
        have hsq2 : p.2 ^ 2 ≤ σ⁻¹ ^ 2 := sq_le_sq' (by nlinarith) hp21
        dsimp [B]
        nlinarith
      · rw [Set.indicator_of_notMem hp, norm_zero]
        dsimp only [B]
        positivity
  rw [integral_prod_symm _ hint]
  let g : ℝ → ℝ := fun z ↦
    (cdf (gaussianReal 0 1) (c⁻¹ * z) - 1 / 2 -
      c⁻¹ * z * gaussianPDFReal 0 1 (c⁻¹ * z)) +
    z ^ 2 * (cdf (gaussianReal 0 1) (c⁻¹ * z) - 1 / 2)
  have hslice : ∀ z2 : ℝ,
      (∫ z1 : ℝ, Set.indicator D (fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) (z1, z2)
        ∂(gaussianReal 0 1)) =
        Set.indicator (Icc (0 : ℝ) σ⁻¹) (fun z ↦ σ ^ 2 * g z) z2 := by
    intro z2
    by_cases hz2 : z2 ∈ Icc (0 : ℝ) σ⁻¹
    · have hz20 : 0 ≤ z2 := hz2.1
      have hz21 : z2 ≤ σ⁻¹ := hz2.2
      have hb_nonneg : 0 ≤ c⁻¹ * z2 := mul_nonneg (inv_nonneg.mpr hc.le) hz20
      have hind1 : (fun z1 : ℝ ↦
          Set.indicator D (fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) (z1, z2)) =
          Set.indicator (Icc (0 : ℝ) (c⁻¹ * z2))
            (fun z1 : ℝ ↦ σ ^ 2 * (z1 ^ 2 + z2 ^ 2)) := by
        ext z1
        have hiff : (z1, z2) ∈ D ↔ z1 ∈ Icc (0 : ℝ) (c⁻¹ * z2) := by
          simp [D, Set.mem_Icc, hz20, hz21]
        by_cases hz1 : z1 ∈ Icc (0 : ℝ) (c⁻¹ * z2)
        · rw [Set.indicator_of_mem (hiff.mpr hz1), Set.indicator_of_mem hz1]
        · rw [Set.indicator_of_notMem (hiff.not.mpr hz1), Set.indicator_of_notMem hz1]
      have hint_sq1 : IntegrableOn (fun z1 : ℝ ↦ z1 ^ 2)
          (Icc (0 : ℝ) (c⁻¹ * z2)) (gaussianReal 0 1) := by
        have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
        have hsq : Integrable (fun z1 : ℝ ↦ z1 ^ 2) (gaussianReal 0 1) := by
          simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow'
        exact hsq.integrableOn
      rw [hind1, integral_indicator measurableSet_Icc, integral_const_mul,
        integral_add hint_sq1 (integrable_const (z2 ^ 2)).integrableOn,
        integral_Icc_sq_gaussianReal hb_nonneg,
        setIntegral_const, smul_eq_mul,
        measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hb_nonneg
          Ioo_subset_Icc_self Subset.rfl,
        Set.indicator_of_mem hz2]
      simp only [cdf_gaussianReal_self 0 one_ne_zero, sub_zero, NNReal.coe_one, Real.sqrt_one,
        div_one, g]
      ring
    · have hind1 : (fun z1 : ℝ ↦
          Set.indicator D (fun p : ℝ × ℝ ↦ σ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) (z1, z2)) = 0 := by
        ext z1
        have hnot : (z1, z2) ∉ D := fun h ↦ hz2 ⟨h.1, h.2.1⟩
        simp [hnot]
      rw [hind1, Pi.zero_def, integral_zero, Set.indicator_of_notMem hz2]
  simp_rw [hslice]
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind_vol : (fun z : ℝ ↦ gaussianPDFReal 0 1 z •
      Set.indicator (Icc (0 : ℝ) σ⁻¹) (fun x ↦ σ ^ 2 * g x) z) =
      Set.indicator (Icc (0 : ℝ) σ⁻¹)
        (fun z : ℝ ↦ σ ^ 2 * (gaussianPDFReal 0 1 z * g z)) := by
    ext z
    by_cases hz : z ∈ Icc (0 : ℝ) σ⁻¹ <;> simp [hz, mul_left_comm]
  rw [hind_vol, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (inv_nonneg.mpr hσ.le),
    intervalIntegral.integral_const_mul]
  congr 1
  let F : ℝ → ℝ := fun z ↦
    -(z * gaussianPDFReal 0 1 z * (cdf (gaussianReal 0 1) (c⁻¹ * z) - 1 / 2)) -
      2 * Real.owensT z c⁻¹
  have hderiv : ∀ z : ℝ, HasDerivAt F (gaussianPDFReal 0 1 z * g z) z := by
    intro z
    have h_zpdf : HasDerivAt (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x)
        ((1 - z ^ 2) * gaussianPDFReal 0 1 z) z := by
      convert (hasDerivAt_id' z).mul (hasDerivAt_gaussianPDFReal 0 1 z) using 1
      simp only [sub_zero, NNReal.coe_one, div_one]
      ring
    have h_cdf : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (c⁻¹ * x) - 1 / 2)
        (c⁻¹ * gaussianPDFReal 0 1 (c⁻¹ * z)) z := by
      have hlin : HasDerivAt (fun x : ℝ ↦ c⁻¹ * x) c⁻¹ z := by
        simpa using (hasDerivAt_id' z).const_mul c⁻¹
      have hc1 : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (c⁻¹ * x))
          (gaussianPDFReal 0 1 (c⁻¹ * z) * c⁻¹) z :=
        HasDerivAt.comp z (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c⁻¹ * z)) hlin
      simpa only [mul_comm] using hc1.sub_const (1 / 2 : ℝ)
    have h_prod := (h_zpdf.mul h_cdf).neg
    have h_ow := (Real.hasDerivAt_owensT_left z c⁻¹).const_mul 2
    convert h_prod.sub h_ow using 1
    dsimp [g]
    ring
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
      funext gaussianPDFReal_zero_one
    rw [heq]
    fun_prop
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hg_cont : Continuous (fun z : ℝ ↦ gaussianPDFReal 0 1 z * g z) := by
    dsimp only [g]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
    (hg_cont.intervalIntegrable 0 σ⁻¹)]
  dsimp [F]
  rw [zero_mul, zero_mul, Real.owensT_zero_left]
  have hinv_cs : c⁻¹ * σ⁻¹ = (c * σ)⁻¹ := by rw [mul_inv, mul_comm]
  have harc : -0 - -(2 * (Real.arctan c⁻¹ / (2 * Real.pi))) = Real.arctan c⁻¹ / Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hinv_cs]
  linear_combination harc

/-! ### 6. Main exact finite-noise risk theorem on `Θ_L` -/

/-- Exact finite-noise risk of the constrained least squares estimator on `Θ_L` at the shared
boundary point `v₁ = (0, 0)` for all `c > 0` and `σ > 0`. -/
theorem lseRisk_thetaL_exact {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    lseRisk σ v1 (thetaL c) =
      -σ * gaussianPDFReal 0 1 σ⁻¹ * cdf (gaussianReal 0 1) (c * σ)⁻¹ +
      σ ^ 2 * ((1 / 2) * (cdf (gaussianReal 0 1) σ⁻¹ - 1 / 2) -
        2 * Real.owensT σ⁻¹ c⁻¹ + Real.arctan c⁻¹ / Real.pi) +
      cdf (gaussianReal 0 1) (-σ⁻¹) *
        (σ ^ 2 * (cdf (gaussianReal 0 1) (c * σ)⁻¹ -
          (c * σ)⁻¹ * gaussianPDFReal 0 1 (c * σ)⁻¹ - 1 / 2) +
          cdf (gaussianReal 0 1) (c * σ)⁻¹) +
      (σ ^ 2 / 2) * (cdf (gaussianReal 0 1) (Real.sqrt (alphaC c) / σ) -
        (Real.sqrt (alphaC c) / σ) * gaussianPDFReal 0 1 (Real.sqrt (alphaC c) / σ) - 1 / 2) +
      alphaC c * (cdf (gaussianReal 0 1) (-(c * σ)⁻¹) *
        cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) / σ)) +
        Real.owensT (c * σ)⁻¹ (Real.sqrt (c ^ 2 + 1)) +
        Real.owensT (Real.sqrt (alphaC c) / σ) (Real.sqrt (c ^ 2 + 1))⁻¹ -
        Real.owensT (c * σ)⁻¹ c) := by
  rw [lseRisk_thetaL_eq_sum_regionRiskL hc hσ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change regionRiskL c σ (regionPieceL c 0) +
    (regionRiskL c σ (regionPieceL c 1) +
    (regionRiskL c σ (regionPieceL c 2) +
    (regionRiskL c σ (regionPieceL c 3) +
    (regionRiskL c σ (regionPieceL c 4) +
    (regionRiskL c σ (regionPieceL c 5) +
    (regionRiskL c σ (regionPieceL c 6) + 0)))))) = _
  rw [regionPieceL_zero, regionPieceL_one, regionPieceL_two, regionPieceL_three,
    regionPieceL_four, regionPieceL_five, regionPieceL_six,
    regionRiskL_thetaL hc hσ, regionRiskL_regionA1 hc, regionRiskL_regionA2 hc hσ,
    regionRiskL_regionA3 hc hσ, regionRiskL_regionA12 hc hσ, regionRiskL_regionA13 hc hσ,
    regionRiskL_regionA23 hc hσ]
  have hs1 : σ ^ 2 * σ⁻¹ = σ := by field_simp [hσ.ne']
  have hs2 : σ / c = σ ^ 2 * (c * σ)⁻¹ := by field_simp [hc.ne', hσ.ne']
  rw [hs2]
  linear_combination
    gaussianPDFReal 0 1 σ⁻¹ * (1 / 2 - cdf (gaussianReal 0 1) (c * σ)⁻¹) * hs1 -
      (1 / 2) * gaussianPDFReal 0 1 σ⁻¹ * hs1

end Papers.arxiv_2601_16041
