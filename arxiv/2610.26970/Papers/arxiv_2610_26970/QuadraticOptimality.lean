module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Gaussian Lower Bounds for
   Distinct Subset Sums in Higher Dimensions", arXiv:2610.26970,
   https://arxiv.org/abs/2610.26970v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_26970.Defs

import PaperLib.Probability.Gaussian.Lattice.ThetaBound
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Optimality of the Quadratic-Form Constant and Enclosing-Ellipsoid Geometry

Explicit cube-vertex second-moment certificate proving optimality of the permutation-invariant
matrix $H = I_k - \frac{1}{k+1}\mathbf{1}\mathbf{1}^{\mathsf T}$ for the quadratic-form constant
$C(A)$ over all real symmetric positive definite $k \times k$ matrices, strict improvement over
$I_k$ for $k \ge 2$, and the geometric interpretation in terms of minimum-volume enclosing
ellipsoids, zero-sum hyperplane projections, and the closed Voronoi cell of the root lattice
$A_k = \mathbb Z^{k+1} \cap \mathbf{1}_{k+1}^{\perp}$ (`arXiv:2610.26970v1`), proved under
standard Lean axioms.

## Main declarations

In namespace `Papers.arxiv_2610_26970`:
* **Cube-vertex distribution and second-moment certificate**: `cubeVertex`,
  `cubeVertex_mem_unitCube`, `vertexCardProb`, `vertexWeight`, `vertexWeight_nonneg`,
  `sum_vertexWeight`, `sum_vertexWeight_mul_card`, `sum_vertexWeight_mul_card_mul_sub_one`,
  `quadForm_optimalMatrix_cubeVertex_of_vertexWeight_ne_zero`, `vertexSecondMoment`,
  `vertexSecondMoment_eq`, `optimalMatrix_mul_one_add_ones`, `one_add_ones_mul_optimalMatrix`,
  `inv_optimalMatrix`, `vertexSecondMoment_eq_smul_inv_optimalMatrix`,
  `vertexSecondMoment_posDef`, `det_vertexSecondMoment`.
* **Quadratic-form optimality and strictness above scalar dimension**:
  `trace_mul_vertexSecondMoment_le_cubeQuadMax`, `det_mul_vertexSecondMoment_le_trace`,
  `det_mul_vertexSecondMoment_le_cubeQuadMax`, `quadFormConst_le_sqrt_div_det_secondMoment`,
  `quadFormConst_le_gaussianBoundConst`, `sSup_quadFormConst_eq_optimalMatrix`,
  `sSup_quadFormConst_eq`, `gaussianBoundConst_one_le`,
  `quadFormConst_one_lt_gaussianBoundConst`, `gaussianBoundConst_one_lt_of_two_le`.
* **Enclosing-ellipsoid geometry and centre-shifting reduction**: `negUnitCube`,
  `signedCubeHull`, `neg_mem_signedCubeHull`, `interior_signedCubeHull_nonempty`,
  `quadFormEllipsoid`, `signedCubeHull_subset_quadFormEllipsoid`,
  `volume_real_quadFormEllipsoid`, `volume_real_quadFormEllipsoid_eq_div_quadFormConst_pow`,
  `quadFormConst_le_iff_volume_real_quadFormEllipsoid_le`,
  `volume_real_quadFormEllipsoid_optimalMatrix_le`,
  `shifted_ellipsoid_reduction`, `volume_real_quadFormEllipsoid_optimalMatrix_le_shifted`.
* **Hyperplane projection and $A_k$ root-lattice Voronoi cell**: `onesVec`,
  `zeroSumHyperplane`, `projZeroSum`, `projZeroSum_apply`, `hyperplaneLift`,
  `inner_hyperplaneLift_eq_quadForm`, `inner_hyperplaneLift`, `norm_sq_hyperplaneLift`,
  `hyperplaneLiftEquiv`, `bijective_hyperplaneLift`, `centeredHalfCube`,
  `image_hyperplaneLift_signedCubeHull`, `image_projZeroSum_unitCube_eq_centeredHalfCube`,
  `image_hyperplaneLift_quadFormEllipsoid`, `rootLatticeA`, `image_coe_rootLatticeA`,
  `voronoiCell_rootLatticeA`.

## Source correspondence

Corresponds to `Erdos_Distinct_Sum_Problem.tex`:
* `\label{sec:optimality}`,
  `\label{eq:vertex-second-moment}`: `cubeVertex`, `vertexCardProb`, `vertexWeight`,
  `sum_vertexWeight`, `vertexSecondMoment`, `vertexSecondMoment_eq`, `inv_optimalMatrix`,
  `vertexSecondMoment_eq_smul_inv_optimalMatrix`, `vertexSecondMoment_posDef`,
  `det_vertexSecondMoment`, `trace_mul_vertexSecondMoment_le_cubeQuadMax`,
  `det_mul_vertexSecondMoment_le_cubeQuadMax`, `quadFormConst_le_gaussianBoundConst`,
  `sSup_quadFormConst_eq_optimalMatrix`, `sSup_quadFormConst_eq`.
* `\label{prop:ellipsoidal-variance}` (strict inequality at $A = I_k$ for $k \ge 2$):
  `quadFormConst_one_lt_gaussianBoundConst`, `gaussianBoundConst_one_lt_of_two_le`.
* `\label{app:geometry}`, `\label{rem:ellipsoid-context}`: `negUnitCube`, `signedCubeHull`,
  `quadFormEllipsoid`, `signedCubeHull_subset_quadFormEllipsoid`,
  `volume_real_quadFormEllipsoid`, `volume_real_quadFormEllipsoid_optimalMatrix_le`,
  `shifted_ellipsoid_reduction`, `zeroSumHyperplane`, `projZeroSum`, `hyperplaneLift`,
  `inner_hyperplaneLift`, `hyperplaneLiftEquiv`, `image_hyperplaneLift_signedCubeHull`,
  `image_projZeroSum_unitCube_eq_centeredHalfCube`, `image_hyperplaneLift_quadFormEllipsoid`,
  `rootLatticeA`, `voronoiCell_rootLatticeA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26970

open scoped Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory PaperLib.MeasureTheory

/-! ### 1. Cube-vertex probability distribution and second-moment matrix -/

/-- Binary cube vertex $v_S \in \{0, 1\}^k \subseteq \mathbb R^k$ with coordinates equal to `1` on
`S` and `0` outside `S`. -/
noncomputable def cubeVertex {k : ℕ} (S : Finset (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if j ∈ S then (1 : ℝ) else 0)

/-- Definitional equation for `cubeVertex`. -/
theorem cubeVertex_def {k : ℕ} (S : Finset (Fin k)) :
    cubeVertex S = WithLp.toLp 2 (fun j ↦ if j ∈ S then (1 : ℝ) else 0) := by
  rw [cubeVertex]

/-- Coordinate evaluation of `cubeVertex S`. -/
@[simp, grind =] theorem cubeVertex_apply {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    cubeVertex S j = if j ∈ S then (1 : ℝ) else 0 := by
  rw [cubeVertex]

/-- Underlying function `(cubeVertex S).ofLp` of `cubeVertex S`. -/
@[simp, grind =] theorem ofLp_cubeVertex {k : ℕ} (S : Finset (Fin k)) :
    (cubeVertex S).ofLp = fun j ↦ if j ∈ S then (1 : ℝ) else 0 := by
  rw [cubeVertex]

/-- Every binary cube vertex `cubeVertex S` belongs to `unitCube k`. -/
theorem cubeVertex_mem_unitCube {k : ℕ} (S : Finset (Fin k)) :
    cubeVertex S ∈ unitCube k := by
  rw [mem_unitCube]
  intro j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Distribution of the number of ones $R = |S|$ for the optimal random cube vertex in dimension
`k`: point mass at `(k + 1) / 2` when `k` is odd, and mixture with weights `(m + 1) / (2 m + 1)` at
`m = k / 2` and `m / (2 m + 1)` at `m + 1` when `k = 2 m` is even. -/
noncomputable def vertexCardProb (k r : ℕ) : ℝ :=
  if k % 2 = 1 then
    if r = (k + 1) / 2 then 1 else 0
  else if r = k / 2 then ((k / 2 : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)
  else if r = k / 2 + 1 then ((k / 2 : ℕ) : ℝ) / ((k : ℝ) + 1)
  else 0

/-- Definitional equation for `vertexCardProb`. -/
theorem vertexCardProb_def (k r : ℕ) :
    vertexCardProb k r =
      if k % 2 = 1 then
        if r = (k + 1) / 2 then 1 else 0
      else if r = k / 2 then ((k / 2 : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)
      else if r = k / 2 + 1 then ((k / 2 : ℕ) : ℝ) / ((k : ℝ) + 1)
      else 0 := by
  rw [vertexCardProb]

/-- `vertexCardProb k r` is nonnegative for all `k` and `r`. -/
theorem vertexCardProb_nonneg (k r : ℕ) : 0 ≤ vertexCardProb k r := by
  rw [vertexCardProb_def]
  split_ifs <;> positivity

/-- Probability weight assigned to a subset `S : Finset (Fin k)`, uniform over subsets of each
cardinality `r = S.card` weighted by `vertexCardProb k r`. -/
noncomputable def vertexWeight {k : ℕ} (S : Finset (Fin k)) : ℝ :=
  vertexCardProb k S.card / (k.choose S.card : ℝ)

/-- Definitional equation for `vertexWeight`. -/
theorem vertexWeight_def {k : ℕ} (S : Finset (Fin k)) :
    vertexWeight S = vertexCardProb k S.card / (k.choose S.card : ℝ) := by
  rw [vertexWeight]

/-- `vertexWeight S` is nonnegative for every `S : Finset (Fin k)`. -/
theorem vertexWeight_nonneg {k : ℕ} (S : Finset (Fin k)) : 0 ≤ vertexWeight S := by
  rw [vertexWeight_def]
  exact div_nonneg (vertexCardProb_nonneg k S.card) (Nat.cast_nonneg _)

private lemma vertexWeight_map_equiv {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) :
    vertexWeight (S.map σ.toEmbedding) = vertexWeight S := by
  rw [vertexWeight_def, vertexWeight_def, Finset.card_map]

private lemma sum_vertexWeight_mul_card_fn {k : ℕ} (f : ℕ → ℝ) :
    ∑ S : Finset (Fin k), vertexWeight S * f S.card =
      ∑ r ∈ Finset.range (k + 1), vertexCardProb k r * f r := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (k + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = r) =
        (Finset.univ : Finset (Fin k)).powersetCard r := by
    ext S; simp [Finset.mem_powersetCard]
  have hchoose_ne : (k.choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hr_le).ne'
  calc ∑ S ∈ Finset.univ with S.card = r, vertexWeight S * f S.card
      = ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (vertexCardProb k r / (k.choose r : ℝ) * f r) := by
        rw [← hfilt]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hcard : S.card = r := (Finset.mem_filter.mp hS).2
        rw [vertexWeight_def, hcard]
    _ = (k.choose r : ℝ) * (vertexCardProb k r / (k.choose r : ℝ) * f r) := by
        simp [Finset.card_powersetCard]
    _ = vertexCardProb k r * f r := by
        field_simp [hchoose_ne]

private lemma sum_range_vertexCardProb_mul {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (k + 1), vertexCardProb k r * f r =
      if k % 2 = 1 then f ((k + 1) / 2)
      else (((k / 2 : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) * f (k / 2) +
        (((k / 2 : ℕ) : ℝ) / ((k : ℝ) + 1)) * f (k / 2 + 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte]
    let m : ℕ := k / 2
    have hk_eq : k = 2 * m := by dsimp [m]; omega
    have hm_pos : 1 ≤ m := by omega
    have hpair_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_singleton.mp hr']
        exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hpair_sub]
    · rw [Finset.sum_pair (by omega)]
      simp [vertexCardProb_def, heven, m]
    · intro r _ hr_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
      simp [vertexCardProb_def, heven, m, hr_not.1, hr_not.2]
  · simp only [hodd, ↓reduceIte]
    have hmem : (k + 1) / 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((k + 1) / 2)]
    · simp [vertexCardProb_def, hodd]
    · intro r _ hr_ne
      simp [vertexCardProb_def, hodd, hr_ne]
    · intro h_abs; exact absurd hmem h_abs

/-- For `1 ≤ k`, `vertexWeight` is a probability distribution on `Finset (Fin k)`. -/
theorem sum_vertexWeight {k : ℕ} (hk : 1 ≤ k) :
    ∑ S : Finset (Fin k), vertexWeight S = 1 := by
  have h := sum_vertexWeight_mul_card_fn (k := k) (fun _ ↦ (1 : ℝ))
  rw [sum_range_vertexCardProb_mul hk (fun _ ↦ (1 : ℝ))] at h
  simp only [mul_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte]
    have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by
      have hnat : k = 2 * (k / 2) := by omega
      exact_mod_cast hnat
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hk_eq]; field_simp [hk1_ne]; ring
  · simp [hodd]

private lemma cubeQuadMax_optimalMatrix_odd_or_even {k : ℕ} (hk : 1 ≤ k) :
    (k % 2 = 1 → cubeQuadMax (optimalMatrix k) = (((k + 1) / 2 : ℕ) : ℝ) / 2) ∧
    (k % 2 = 0 → cubeQuadMax (optimalMatrix k) =
      ((k / 2 : ℕ) : ℝ) * (((k / 2 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) := by
  rw [cubeQuadMax_optimalMatrix hk]
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · let r : ℕ := (k + 1) / 2
    have hk1 : k + 1 = 2 * r := by dsimp [r]; omega
    have hsq : (k + 1) ^ 2 / 4 = r * r := by
      rw [hk1, show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_right _ (by omega)]
    have hk1_real : (k : ℝ) + 1 = 2 * (r : ℝ) := by exact_mod_cast hk1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by dsimp [r]; omega)
    rw [hsq, hk1_real, Nat.cast_mul]; change (r : ℝ) * (r : ℝ) / (2 * (r : ℝ)) = (r : ℝ) / 2
    field_simp [hr_pos.ne']
  · let m : ℕ := k / 2
    have hk_eq : k = 2 * m := by dsimp [m]; omega
    have hsq : (k + 1) ^ 2 / 4 = m * (m + 1) := by
      rw [hk_eq, show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring,
        Nat.add_mul_div_left _ _ (by omega)]
      simp
    rw [hsq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- First moment of the subset cardinality: $\mathbb E[|S|] = 2 b_H$ for `1 ≤ k`. -/
theorem sum_vertexWeight_mul_card {k : ℕ} (hk : 1 ≤ k) :
    ∑ S : Finset (Fin k), vertexWeight S * (S.card : ℝ) =
      2 * cubeQuadMax (optimalMatrix k) := by
  rw [sum_vertexWeight_mul_card_fn (fun r ↦ (r : ℝ)), sum_range_vertexCardProb_mul hk]
  obtain ⟨h_odd, h_even⟩ := cubeQuadMax_optimalMatrix_odd_or_even hk
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, h_even heven, Nat.cast_add, Nat.cast_one]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]; ring
  · simp only [hodd, ↓reduceIte, h_odd hodd]
    ring

/-- Second factorial moment of the subset cardinality:
$\mathbb E[|S|(|S| - 1)] = (k - 1) b_H$ for `1 ≤ k`. -/
theorem sum_vertexWeight_mul_card_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ S : Finset (Fin k), vertexWeight S * ((S.card : ℝ) * ((S.card : ℝ) - 1)) =
      ((k : ℝ) - 1) * cubeQuadMax (optimalMatrix k) := by
  rw [sum_vertexWeight_mul_card_fn (fun r ↦ (r : ℝ) * ((r : ℝ) - 1)),
    sum_range_vertexCardProb_mul hk]
  obtain ⟨h_odd, h_even⟩ := cubeQuadMax_optimalMatrix_odd_or_even hk
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, h_even heven, Nat.cast_add, Nat.cast_one]
    have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by
      have hnat : k = 2 * (k / 2) := by omega
      exact_mod_cast hnat
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hk_eq]; field_simp [hk1_ne]; ring
  · simp only [hodd, ↓reduceIte, h_odd hodd]
    let r : ℕ := (k + 1) / 2
    have hk_eq : (k : ℝ) = 2 * (r : ℝ) - 1 := by
      have hnat : k + 1 = 2 * r := by dsimp [r]; omega
      have hreal : (k : ℝ) + 1 = 2 * (r : ℝ) := by exact_mod_cast hnat
      linarith
    change (r : ℝ) * ((r : ℝ) - 1) = ((k : ℝ) - 1) * ((r : ℝ) / 2)
    rw [hk_eq]; ring

/-- Support sharpness: every cube vertex `cubeVertex S` with nonzero probability weight attains
`cubeQuadMax (optimalMatrix k)` under `optimalMatrix k`. -/
theorem quadForm_optimalMatrix_cubeVertex_of_vertexWeight_ne_zero {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin k)} (hS : vertexWeight S ≠ 0) :
    (cubeVertex S).ofLp ⬝ᵥ (optimalMatrix k *ᵥ (cubeVertex S).ofLp) =
      cubeQuadMax (optimalMatrix k) := by
  have hp_ne : vertexCardProb k S.card ≠ 0 := fun h0 ↦ by
    rw [vertexWeight_def, h0, zero_div] at hS; exact hS rfl
  have hsum : ∑ j : Fin k, (cubeVertex S).ofLp j = (S.card : ℝ) := by simp
  have hsq : ∑ j : Fin k, (cubeVertex S).ofLp j ^ 2 = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ show (cubeVertex S).ofLp j ^ 2 = (cubeVertex S).ofLp j by
      by_cases hj : j ∈ S <;> simp [hj], hsum]
  rw [quadForm_optimalMatrix, hsq, hsum, cubeQuadMax_optimalMatrix hk]
  have hcard_opt : S.card * (k + 1 - S.card) = (k + 1) ^ 2 / 4 := by
    rw [vertexCardProb_def] at hp_ne
    rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
    · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte] at hp_ne
      let m : ℕ := k / 2
      have hk_eq : k = 2 * m := by dsimp [m]; omega
      have hdiv : (k + 1) ^ 2 / 4 = m * (m + 1) := by
        rw [hk_eq, show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring,
          Nat.add_mul_div_left _ _ (by omega)]; simp
      rw [hdiv]
      by_cases hr1 : S.card = m
      · rw [hr1, hk_eq, show 2 * m + 1 - m = m + 1 by omega]
      · simp only [show S.card ≠ k / 2 from hr1, ↓reduceIte] at hp_ne
        by_cases hr2 : S.card = m + 1
        · rw [hr2, hk_eq, show 2 * m + 1 - (m + 1) = m by omega, mul_comm]
        · simp [show S.card ≠ k / 2 + 1 from hr2] at hp_ne
    · simp only [hodd, ↓reduceIte] at hp_ne
      by_cases hr : S.card = (k + 1) / 2
      · let r : ℕ := (k + 1) / 2
        have hk1 : k + 1 = 2 * r := by dsimp [r]; omega
        rw [hr, show (k + 1) / 2 = r from rfl, hk1, show 2 * r - r = r by omega,
          show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_right _ (by omega)]
      · simp [hr] at hp_ne
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcard_le : S.card ≤ k + 1 := Nat.le_succ_of_le (by simpa using S.card_le_univ)
  rw [← hcard_opt, Nat.cast_mul, Nat.cast_sub hcard_le]
  push_cast; field_simp [hk1_ne]

/-- Uncentred second-moment matrix $S = \mathbb E[V V^{\mathsf T}]$ of the random cube vertex
under `vertexWeight`. -/
noncomputable def vertexSecondMoment (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ S : Finset (Fin k),
    vertexWeight S • Matrix.vecMulVec (cubeVertex S).ofLp (cubeVertex S).ofLp

/-- Definitional equation for `vertexSecondMoment`. -/
theorem vertexSecondMoment_def (k : ℕ) :
    vertexSecondMoment k =
      ∑ S : Finset (Fin k),
        vertexWeight S • Matrix.vecMulVec (cubeVertex S).ofLp (cubeVertex S).ofLp := by
  rw [vertexSecondMoment]

/-- Entrywise evaluation of `vertexSecondMoment k`. -/
@[simp, grind =] theorem vertexSecondMoment_apply (k : ℕ) (i j : Fin k) :
    vertexSecondMoment k i j =
      ∑ S : Finset (Fin k), vertexWeight S * (cubeVertex S i * cubeVertex S j) := by
  simp [vertexSecondMoment_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma vertexSecondMoment_perm (k : ℕ) (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    vertexSecondMoment k (σ i) (σ j) = vertexSecondMoment k i j := by
  rw [vertexSecondMoment_apply, vertexSecondMoment_apply]
  let e : Finset (Fin k) ≃ Finset (Fin k) :=
    { toFun := fun S ↦ S.map σ.toEmbedding
      invFun := fun S ↦ S.map σ.symm.toEmbedding
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun S ↦ by ext x; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  dsimp [e]
  rw [vertexWeight_map_equiv]
  simp [cubeVertex_apply]

private lemma vertexSecondMoment_diag_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    vertexSecondMoment k i i = 2 * cubeQuadMax (optimalMatrix k) / (k : ℝ) := by
  have hconst : ∀ j : Fin k, vertexSecondMoment k j j = vertexSecondMoment k i i := fun j ↦ by
    simpa using vertexSecondMoment_perm k (Equiv.swap i j) i i
  have hsum : ∑ j : Fin k, vertexSecondMoment k j j = 2 * cubeQuadMax (optimalMatrix k) := by
    calc ∑ j : Fin k, vertexSecondMoment k j j
        = ∑ j : Fin k, ∑ S : Finset (Fin k),
            vertexWeight S * (if j ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [vertexSecondMoment_apply]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hj : j ∈ S <;> simp [hj]
      _ = ∑ S : Finset (Fin k),
            vertexWeight S * (∑ j : Fin k, if j ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ S : Finset (Fin k), vertexWeight S * (S.card : ℝ) := by simp
      _ = 2 * cubeQuadMax (optimalMatrix k) := sum_vertexWeight_mul_card hk
  have hsum' : ∑ j : Fin k, vertexSecondMoment k j j = (k : ℝ) * vertexSecondMoment k i i := by
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hk_ne (by linarith)

private lemma vertexSecondMoment_offDiag_eq {k : ℕ} (hk : 1 ≤ k) {i j : Fin k} (hij : i ≠ j) :
    vertexSecondMoment k i j = cubeQuadMax (optimalMatrix k) / (k : ℝ) := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hsub : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hij (Subsingleton.elim i j)
  have hsymm : ∀ a b : Fin k, vertexSecondMoment k a b = vertexSecondMoment k b a := fun a b ↦ by
    rw [vertexSecondMoment_apply, vertexSecondMoment_apply]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have hfix : ∀ a b₁ b₂ : Fin k, b₁ ≠ a → b₂ ≠ a →
      vertexSecondMoment k a b₁ = vertexSecondMoment k a b₂ := fun a b₁ b₂ hb₁ hb₂ ↦ by
    have h := vertexSecondMoment_perm k (Equiv.swap b₁ b₂) a b₁
    rw [Equiv.swap_apply_of_ne_of_ne hb₁.symm hb₂.symm, Equiv.swap_apply_left] at h
    exact h.symm
  have hoff_const : ∀ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
      vertexSecondMoment k p.1 p.2 = vertexSecondMoment k i j := by
    intro ⟨a, b⟩ hp
    have hab : a ≠ b := (Finset.mem_offDiag.mp hp).2.2
    by_cases hbi : b = i
    · subst hbi
      rw [hsymm a b, hfix b a j hab hij.symm]
    · have hbi' : b ≠ i := hbi
      rw [hsymm a b, hfix b a i hab hbi'.symm, hsymm b i, hfix i b j hbi' hij.symm]
  have hsum_off :
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, vertexSecondMoment k p.1 p.2 =
        ((k : ℝ) - 1) * cubeQuadMax (optimalMatrix k) := by
    calc ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, vertexSecondMoment k p.1 p.2
        = ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
            ∑ S : Finset (Fin k),
              vertexWeight S * (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [vertexSecondMoment_apply]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2]
      _ = ∑ S : Finset (Fin k), vertexWeight S *
            ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
              (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ S : Finset (Fin k), vertexWeight S * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun S _ ↦ congrArg (vertexWeight S * ·) ?_
          have hfilt :
              ((Finset.univ : Finset (Fin k)).offDiag.filter
                (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S)) = S.offDiag := by
            ext p; simp [Finset.mem_offDiag]; tauto
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul,
            mul_one, Nat.cast_sub (Nat.le_mul_self S.card), Nat.cast_mul]
          ring
      _ = ((k : ℝ) - 1) * cubeQuadMax (optimalMatrix k) :=
          sum_vertexWeight_mul_card_mul_sub_one hk
  have hoff_card :
      (((Finset.univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul]
    ring
  have hsum_off' :
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, vertexSecondMoment k p.1 p.2 =
        (k : ℝ) * ((k : ℝ) - 1) * vertexSecondMoment k i j := by
    rw [Finset.sum_congr rfl hoff_const, Finset.sum_const, nsmul_eq_mul, hoff_card]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    linarith
  have hmul : (k : ℝ) * ((k : ℝ) - 1) * vertexSecondMoment k i j =
      ((k : ℝ) - 1) * cubeQuadMax (optimalMatrix k) := hsum_off'.symm.trans hsum_off
  have hmul' : (k : ℝ) * vertexSecondMoment k i j = cubeQuadMax (optimalMatrix k) :=
    mul_left_cancel₀ hk1_ne (by linarith)
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Exact closed form $S = \frac{b_H}{k}(I_k + \mathbf{1}\mathbf{1}^{\mathsf T})$ of the cube-vertex
second-moment matrix for `1 ≤ k`. -/
theorem vertexSecondMoment_eq {k : ℕ} (hk : 1 ≤ k) :
    vertexSecondMoment k =
      (cubeQuadMax (optimalMatrix k) / (k : ℝ)) • (1 + Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [vertexSecondMoment_diag_eq hk i]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
      smul_eq_mul]
    ring
  · rw [vertexSecondMoment_offDiag_eq hk hij]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij]

/-- Right-inverse identity $H(I_k + \mathbf{1}\mathbf{1}^{\mathsf T}) = I_k$. -/
theorem optimalMatrix_mul_one_add_ones (k : ℕ) :
    optimalMatrix k * (1 + Matrix.of (fun _ _ ↦ (1 : ℝ))) = 1 := by
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (k : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  change optimalMatrix k * (1 + J) = 1
  rw [optimalMatrix_def, show Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)) = J from rfl,
    sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hJJ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, J,
    Matrix.of_apply, smul_eq_mul, mul_one]
  split_ifs <;> { field_simp [hk1_ne]; ring }

/-- Left-inverse identity $(I_k + \mathbf{1}\mathbf{1}^{\mathsf T}) H = I_k$. -/
theorem one_add_ones_mul_optimalMatrix (k : ℕ) :
    (1 + Matrix.of (fun _ _ ↦ (1 : ℝ))) * optimalMatrix k = 1 := by
  have h := congrArg Matrix.transpose (optimalMatrix_mul_one_add_ones k)
  have h1 : (1 + Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)))ᵀ =
      1 + Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rwa [Matrix.transpose_mul, (optimalMatrix_isSymm k).eq, h1, Matrix.transpose_one] at h

/-- Inverse formula $H^{-1} = I_k + \mathbf{1}\mathbf{1}^{\mathsf T}$ for `optimalMatrix k`. -/
theorem inv_optimalMatrix (k : ℕ) :
    (optimalMatrix k)⁻¹ = 1 + Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  Matrix.inv_eq_right_inv (optimalMatrix_mul_one_add_ones k)

/-- Proportional-inverse identity $S = \frac{b_H}{k} H^{-1}$ for `1 ≤ k`. -/
theorem vertexSecondMoment_eq_smul_inv_optimalMatrix {k : ℕ} (hk : 1 ≤ k) :
    vertexSecondMoment k = (cubeQuadMax (optimalMatrix k) / (k : ℝ)) • (optimalMatrix k)⁻¹ := by
  rw [vertexSecondMoment_eq hk, inv_optimalMatrix]

/-- For `1 ≤ k`, the second-moment matrix `vertexSecondMoment k` is symmetric and positive
definite. -/
theorem vertexSecondMoment_posDef {k : ℕ} (hk : 1 ≤ k) :
    (vertexSecondMoment k).PosDef := by
  have hc_pos : 0 < cubeQuadMax (optimalMatrix k) / (k : ℝ) :=
    div_pos (cubeQuadMax_pos hk (optimalMatrix_posDef k)) (Nat.cast_pos.mpr hk)
  have hJ_symm : (vertexSecondMoment k).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hij' : i ≠ j := hij
      rw [Matrix.transpose_apply, vertexSecondMoment_offDiag_eq hk hij'.symm,
        vertexSecondMoment_offDiag_eq hk hij']
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hJ_symm fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsq_pos : 0 < ∑ i : Fin k, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  change 0 < x ⬝ᵥ (vertexSecondMoment k *ᵥ x)
  have hquad :
      x ⬝ᵥ (vertexSecondMoment k *ᵥ x) =
        (cubeQuadMax (optimalMatrix k) / (k : ℝ)) *
          ((∑ i : Fin k, x i ^ 2) + (∑ i : Fin k, x i) ^ 2) := by
    rw [vertexSecondMoment_eq hk, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  rw [hquad]
  exact mul_pos hc_pos (add_pos_of_pos_of_nonneg hsq_pos (sq_nonneg _))

/-- Determinant formula $\det S = (b_H / k)^k (k + 1)$ for `1 ≤ k`. -/
theorem det_vertexSecondMoment {k : ℕ} (hk : 1 ≤ k) :
    (vertexSecondMoment k).det =
      (cubeQuadMax (optimalMatrix k) / (k : ℝ)) ^ k * ((k : ℝ) + 1) := by
  have hmul :
      vertexSecondMoment k * optimalMatrix k =
        (cubeQuadMax (optimalMatrix k) / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [vertexSecondMoment_eq hk, smul_mul_assoc, one_add_ones_mul_optimalMatrix]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, det_optimalMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one] at hdet
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  exact (div_eq_iff hk1_ne).mp (by simpa [div_eq_mul_inv] using hdet)

/-! ### 2. Trace–determinant bound and optimality of $C(H) = C_k$ -/

private lemma trace_mul_vecMulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    (A * Matrix.vecMulVec v v).trace = v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expectation identity $\mathbb E[V^{\mathsf T} A V] = \mathrm{tr}(A S)$ and upper bound
$\mathrm{tr}(A S) \le b_A$ for `1 ≤ k`. -/
theorem trace_mul_vertexSecondMoment_le_cubeQuadMax {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (A * vertexSecondMoment k).trace =
      ∑ S : Finset (Fin k),
        vertexWeight S * ((cubeVertex S).ofLp ⬝ᵥ (A *ᵥ (cubeVertex S).ofLp)) ∧
      (A * vertexSecondMoment k).trace ≤ cubeQuadMax A := by
  have htr :
      (A * vertexSecondMoment k).trace =
        ∑ S : Finset (Fin k),
          vertexWeight S * ((cubeVertex S).ofLp ⬝ᵥ (A *ᵥ (cubeVertex S).ofLp)) := by
    rw [vertexSecondMoment_def, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]
  refine ⟨htr, htr.trans_le ?_⟩
  calc ∑ S : Finset (Fin k),
        vertexWeight S * ((cubeVertex S).ofLp ⬝ᵥ (A *ᵥ (cubeVertex S).ofLp))
      ≤ ∑ S : Finset (Fin k), vertexWeight S * cubeQuadMax A :=
        Finset.sum_le_sum fun S _ ↦
          mul_le_mul_of_nonneg_left
            (quadForm_le_cubeQuadMax A (cubeVertex_mem_unitCube S))
            (vertexWeight_nonneg S)
    _ = cubeQuadMax A := by rw [← Finset.sum_mul, sum_vertexWeight hk, one_mul]

private lemma posDef_sqrt_mul_vertexSecondMoment_mul_sqrt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A * vertexSecondMoment k * CFC.sqrt A).PosDef := by
  have hS : (vertexSecondMoment k).PosDef := vertexSecondMoment_posDef hk
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsqrt_symm : (CFC.sqrt A).IsSymm := hsqrt_psd.isHermitian
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA_nonneg
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_sqrt_mul_mul_sqrt A hS.isHermitian) fun x hx ↦ ?_
  let y : Fin k → ℝ := CFC.sqrt A *ᵥ x
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hAx : A *ᵥ x = 0 := by
      rw [← hsq, ← Matrix.mulVec_mulVec, show CFC.sqrt A *ᵥ x = 0 from hy0, Matrix.mulVec_zero]
    have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx
    rw [hAx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hquad :
      x ⬝ᵥ ((CFC.sqrt A * vertexSecondMoment k * CFC.sqrt A) *ᵥ x) =
        y ⬝ᵥ (vertexSecondMoment k *ᵥ y) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsqrt_symm.eq]
  change 0 < x ⬝ᵥ ((CFC.sqrt A * vertexSecondMoment k * CFC.sqrt A) *ᵥ x)
  rw [hquad]
  exact hS.dotProduct_mulVec_pos hy_ne

/-- Matrix arithmetic–geometric mean inequality on $A^{1/2} S A^{1/2}$:
$k (\det A \det S)^{1/k} \le \mathrm{tr}(A S)$ for `1 ≤ k` and positive definite `A`. -/
theorem det_mul_vertexSecondMoment_le_trace {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    (k : ℝ) * (A.det * (vertexSecondMoment k).det) ^ (1 / (k : ℝ)) ≤
      (A * vertexSecondMoment k).trace := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let M : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt A * vertexSecondMoment k * CFC.sqrt A
  have hM : M.PosDef := posDef_sqrt_mul_vertexSecondMoment_mul_sqrt hk hA
  have hsq : CFC.sqrt A * CFC.sqrt A = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hdetM : M.det = A.det * (vertexSecondMoment k).det := by
    calc M.det
        = (CFC.sqrt A).det * (vertexSecondMoment k).det * (CFC.sqrt A).det := by
          simp [M, Matrix.det_mul]
      _ = ((CFC.sqrt A).det * (CFC.sqrt A).det) * (vertexSecondMoment k).det := by ring
      _ = A.det * (vertexSecondMoment k).det := by rw [← Matrix.det_mul, hsq]
  have htrM : M.trace = (A * vertexSecondMoment k).trace := by
    rw [hA.posSemidef.trace_sqrt_mul_mul_sqrt (vertexSecondMoment k), Matrix.trace_mul_comm]
  have hamgm :=
    PaperLib.Matrix.PosSemidef.det_rpow_inv_card_le_trace_div_card hM.posSemidef
  rw [Fintype.card_fin, hdetM, htrM] at hamgm
  have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < (k : ℝ))).mp hamgm
  linarith

/-- Combined lower bound $k (\det A \det S)^{1/k} \le b_A$ for `1 ≤ k` and positive definite `A`. -/
theorem det_mul_vertexSecondMoment_le_cubeQuadMax {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    (k : ℝ) * (A.det * (vertexSecondMoment k).det) ^ (1 / (k : ℝ)) ≤ cubeQuadMax A :=
  (det_mul_vertexSecondMoment_le_trace hk hA).trans
    (trace_mul_vertexSecondMoment_le_cubeQuadMax hk A).2

private lemma rpow_det_vertexSecondMoment {k : ℕ} (hk : 1 ≤ k) :
    (vertexSecondMoment k).det ^ (1 / (k : ℝ)) =
      (cubeQuadMax (optimalMatrix k) / (k : ℝ)) /
        (optimalMatrix k).det ^ (1 / (k : ℝ)) := by
  have hbH_pos : 0 < cubeQuadMax (optimalMatrix k) :=
    cubeQuadMax_pos hk (optimalMatrix_posDef k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : 0 < cubeQuadMax (optimalMatrix k) / (k : ℝ) := div_pos hbH_pos hk_pos
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  rw [det_vertexSecondMoment hk, det_optimalMatrix, one_div ((k : ℝ) + 1),
    Real.mul_rpow (pow_nonneg hc_pos.le k) hk1_pos.le,
    ← Real.rpow_natCast (cubeQuadMax (optimalMatrix k) / (k : ℝ)) k,
    ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    Real.inv_rpow hk1_pos.le, div_inv_eq_mul]

private lemma sqrt_two_div_pi_mul_det_vertexSecondMoment_rpow {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (2 / Real.pi) * (vertexSecondMoment k).det ^ (-(1 / (2 * (k : ℝ)))) =
      gaussianBoundConst k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_pos : 0 < (vertexSecondMoment k).det := (vertexSecondMoment_posDef hk).det_pos
  have hbH_pos : 0 < cubeQuadMax (optimalMatrix k) :=
    cubeQuadMax_pos hk (optimalMatrix_posDef k)
  have hH_pos : 0 < (optimalMatrix k).det := (optimalMatrix_posDef k).det_pos
  have h1 := congrArg Real.sqrt (rpow_det_vertexSecondMoment hk)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS_pos.le,
    show (1 / (k : ℝ)) * (1 / 2) = 1 / (2 * (k : ℝ)) by ring,
    Real.sqrt_div (div_nonneg hbH_pos.le hk_pos.le), Real.sqrt_div hbH_pos.le,
    Real.sqrt_eq_rpow ((optimalMatrix k).det ^ _), ← Real.rpow_mul hH_pos.le,
    show (1 / (k : ℝ)) * (1 / 2) = 1 / (2 * (k : ℝ)) by ring] at h1
  rw [← quadFormConst_optimalMatrix hk, quadFormConst_def,
    show 2 * (k : ℝ) / Real.pi = (2 / Real.pi) * (k : ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.rpow_neg hS_pos.le, h1]
  have hsk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsb_ne : Real.sqrt (cubeQuadMax (optimalMatrix k)) ≠ 0 :=
    (Real.sqrt_pos.mpr hbH_pos).ne'
  have hdet_ne : (optimalMatrix k).det ^ (1 / (2 * (k : ℝ))) ≠ 0 :=
    (Real.rpow_pos_of_pos hH_pos _).ne'
  field_simp [hsk_ne, hsb_ne, hdet_ne]

/-- Certificate bound $C(A) \le \sqrt{2 / \pi}\,(\det S)^{-1/(2k)}$ for `1 ≤ k` and positive
definite `A`. -/
theorem quadFormConst_le_sqrt_div_det_secondMoment {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    quadFormConst A ≤
      Real.sqrt (2 / Real.pi) * (vertexSecondMoment k).det ^ (-(1 / (2 * (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_pos : 0 < (vertexSecondMoment k).det := (vertexSecondMoment_posDef hk).det_pos
  have hbA_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  have hdet_le := det_mul_vertexSecondMoment_le_cubeQuadMax hk hA
  rw [Real.mul_rpow hA.det_pos.le hS_pos.le] at hdet_le
  have hsqrt_le := Real.sqrt_le_sqrt hdet_le
  rw [Real.sqrt_mul hk_pos.le, Real.sqrt_mul (Real.rpow_nonneg hA.det_pos.le _)] at hsqrt_le
  have hrpow_A : Real.sqrt (A.det ^ (1 / (k : ℝ))) = A.det ^ (1 / (2 * (k : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA.det_pos.le]; congr 1; ring
  have hrpow_S :
      Real.sqrt ((vertexSecondMoment k).det ^ (1 / (k : ℝ))) =
        (vertexSecondMoment k).det ^ (1 / (2 * (k : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS_pos.le]; congr 1; ring
  rw [hrpow_A, hrpow_S] at hsqrt_le
  have hS_rpow_pos : 0 < (vertexSecondMoment k).det ^ (1 / (2 * (k : ℝ))) :=
    Real.rpow_pos_of_pos hS_pos _
  rw [quadFormConst_def, show 2 * (k : ℝ) / Real.pi = (2 / Real.pi) * (k : ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.rpow_neg hS_pos.le, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.sqrt_pos.mpr hbA_pos) hS_rpow_pos]
  calc Real.sqrt (2 / Real.pi) * Real.sqrt (k : ℝ) * A.det ^ (1 / (2 * (k : ℝ))) *
        (vertexSecondMoment k).det ^ (1 / (2 * (k : ℝ)))
      = Real.sqrt (2 / Real.pi) *
          (Real.sqrt (k : ℝ) * (A.det ^ (1 / (2 * (k : ℝ))) *
            (vertexSecondMoment k).det ^ (1 / (2 * (k : ℝ))))) := by ring
    _ ≤ Real.sqrt (2 / Real.pi) * Real.sqrt (cubeQuadMax A) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)

/-- Upper bound $C(A) \le C_k$ for every positive definite $k \times k$ real matrix `A`
(`1 ≤ k`). -/
theorem quadFormConst_le_gaussianBoundConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    quadFormConst A ≤ gaussianBoundConst k :=
  (quadFormConst_le_sqrt_div_det_secondMoment hk hA).trans_eq
    (sqrt_two_div_pi_mul_det_vertexSecondMoment_rpow hk)

/-- The supremum of `quadFormConst A` over all real symmetric positive definite $k \times k$
matrices is attained at `optimalMatrix k` (`1 ≤ k`). -/
theorem sSup_quadFormConst_eq_optimalMatrix {k : ℕ} (hk : 1 ≤ k) :
    sSup (quadFormConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}) =
      quadFormConst (optimalMatrix k) := by
  have hbdd : BddAbove (quadFormConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}) :=
    ⟨gaussianBoundConst k, by
      rintro _ ⟨A, hA, rfl⟩
      exact quadFormConst_le_gaussianBoundConst hk hA⟩
  have hne : (quadFormConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}).Nonempty :=
    ⟨quadFormConst (optimalMatrix k), optimalMatrix k, optimalMatrix_posDef k, rfl⟩
  apply le_antisymm
  · rw [csSup_le_iff hbdd hne, Set.forall_mem_image]
    intro A hA
    exact (quadFormConst_le_gaussianBoundConst hk hA).trans_eq
      (quadFormConst_optimalMatrix hk).symm
  · exact le_csSup hbdd ⟨optimalMatrix k, optimalMatrix_posDef k, rfl⟩

/-- Optimality of the quadratic-form constant: $\sup_{A \succ 0} C(A) = C_k$ for every `1 ≤ k`. -/
theorem sSup_quadFormConst_eq {k : ℕ} (hk : 1 ≤ k) :
    sSup (quadFormConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}) =
      gaussianBoundConst k :=
  (sSup_quadFormConst_eq_optimalMatrix hk).trans (quadFormConst_optimalMatrix hk)

/-- Monotonicity above dimension `1`: `gaussianBoundConst 1 ≤ gaussianBoundConst k` for `1 ≤ k`. -/
theorem gaussianBoundConst_one_le {k : ℕ} (hk : 1 ≤ k) :
    gaussianBoundConst 1 ≤ gaussianBoundConst k := by
  rw [← quadFormConst_one hk]
  exact quadFormConst_le_gaussianBoundConst hk Matrix.PosDef.one

/-- Strict suboptimality of the identity matrix `I_k` in dimension `2 ≤ k`:
`quadFormConst 1 < gaussianBoundConst k`. -/
theorem quadFormConst_one_lt_gaussianBoundConst {k : ℕ} (hk : 2 ≤ k) :
    quadFormConst (1 : Matrix (Fin k) (Fin k) ℝ) < gaussianBoundConst k := by
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hS : (vertexSecondMoment k).PosDef := vertexSecondMoment_posDef hk1
  have hbH_pos : 0 < cubeQuadMax (optimalMatrix k) :=
    cubeQuadMax_pos hk1 (optimalMatrix_posDef k)
  have hne_smul : ∀ c : ℝ, vertexSecondMoment k ≠ c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    intro c hc
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have h01 := congrFun (congrFun hc i₀) i₁
    rw [vertexSecondMoment_eq hk1] at h01
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hi, Matrix.of_apply,
      zero_add, smul_eq_mul, mul_one, mul_zero] at h01
    exact (div_pos hbH_pos hk_pos).ne' h01
  have hlt :=
    PaperLib.Matrix.PosDef.det_rpow_inv_card_lt_trace_div_card_of_ne_smul_one hS hne_smul
  rw [Fintype.card_fin] at hlt
  have htr_le : (vertexSecondMoment k).trace ≤ (k : ℝ) := by
    have h := (trace_mul_vertexSecondMoment_le_cubeQuadMax hk1 (1 : Matrix (Fin k) (Fin k) ℝ)).2
    rwa [Matrix.one_mul, cubeQuadMax_one] at h
  have hdet_lt_one : (vertexSecondMoment k).det ^ (1 / (k : ℝ)) < 1 :=
    hlt.trans_le ((div_le_one hk_pos).mpr htr_le)
  have hsqrt_lt : (vertexSecondMoment k).det ^ (1 / (2 * (k : ℝ))) < 1 := by
    have h := Real.sqrt_lt_sqrt (Real.rpow_nonneg hS.det_pos.le _) hdet_lt_one
    rwa [Real.sqrt_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hS.det_pos.le,
      show (1 / (k : ℝ)) * (1 / 2) = 1 / (2 * (k : ℝ)) by ring] at h
  have hgt_one : 1 < (vertexSecondMoment k).det ^ (-(1 / (2 * (k : ℝ)))) := by
    rw [Real.rpow_neg hS.det_pos.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hS.det_pos _)]
    exact hsqrt_lt
  rw [quadFormConst_one hk1, gaussianBoundConst_one,
    ← sqrt_two_div_pi_mul_det_vertexSecondMoment_rpow hk1]
  exact lt_mul_of_one_lt_right (Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)) hgt_one

/-- Strict dimension improvement `gaussianBoundConst 1 < gaussianBoundConst k` for every `2 ≤ k`. -/
theorem gaussianBoundConst_one_lt_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    gaussianBoundConst 1 < gaussianBoundConst k := by
  rw [← quadFormConst_one (by omega : 1 ≤ k)]
  exact quadFormConst_one_lt_gaussianBoundConst hk

/-! ### 3. Enclosing-ellipsoid geometry and centre-shifting reduction -/

/-- Negated unit cube $[-1, 0]^k$ inside `EuclideanSpace ℝ (Fin k)`. -/
def negUnitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {u | ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0}

/-- Definitional equation for `negUnitCube`. -/
theorem negUnitCube_def (k : ℕ) :
    negUnitCube k = {u | ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0} := by rw [negUnitCube]

/-- Membership characterization for `negUnitCube k`. -/
@[simp, grind =] theorem mem_negUnitCube {k : ℕ} {u : EuclideanSpace ℝ (Fin k)} :
    u ∈ negUnitCube k ↔ ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0 := by rw [negUnitCube_def]; rfl

/-- Symmetric convex body $K = \mathrm{conv}([0, 1]^k \cup [-1, 0]^k)$. -/
def signedCubeHull (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  convexHull ℝ (unitCube k ∪ negUnitCube k)

/-- Definitional equation for `signedCubeHull`. -/
theorem signedCubeHull_def (k : ℕ) :
    signedCubeHull k = convexHull ℝ (unitCube k ∪ negUnitCube k) := by rw [signedCubeHull]

/-- `signedCubeHull k` is convex. -/
theorem convex_signedCubeHull (k : ℕ) : Convex ℝ (signedCubeHull k) := by
  rw [signedCubeHull_def]; exact convex_convexHull ℝ _

/-- `unitCube k` is contained in `signedCubeHull k`. -/
theorem unitCube_subset_signedCubeHull (k : ℕ) : unitCube k ⊆ signedCubeHull k := by
  rw [signedCubeHull_def]; exact Set.subset_union_left.trans (subset_convexHull ℝ _)

/-- `negUnitCube k` is contained in `signedCubeHull k`. -/
theorem negUnitCube_subset_signedCubeHull (k : ℕ) : negUnitCube k ⊆ signedCubeHull k := by
  rw [signedCubeHull_def]; exact Set.subset_union_right.trans (subset_convexHull ℝ _)

/-- Origin symmetry of `signedCubeHull k`: `x ∈ signedCubeHull k → -x ∈ signedCubeHull k`. -/
theorem neg_mem_signedCubeHull {k : ℕ} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ signedCubeHull k) : -x ∈ signedCubeHull k := by
  have hconv : Convex ℝ
      ((-LinearMap.id : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) ⁻¹'
        signedCubeHull k) := (convex_signedCubeHull k).linear_preimage _
  have hsub : unitCube k ∪ negUnitCube k ⊆
      ((-LinearMap.id : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) ⁻¹'
        signedCubeHull k) := by
    rintro u (hu | hu)
    · refine negUnitCube_subset_signedCubeHull k (mem_negUnitCube.mpr fun j ↦ ?_)
      obtain ⟨h0, h1⟩ := mem_unitCube.mp hu j
      exact ⟨by simp; linarith, by simp; linarith⟩
    · refine unitCube_subset_signedCubeHull k (mem_unitCube.mpr fun j ↦ ?_)
      obtain ⟨h0, h1⟩ := mem_negUnitCube.mp hu j
      exact ⟨by simp; linarith, by simp; linarith⟩
  rw [signedCubeHull_def] at hx
  exact convexHull_min hsub hconv hx

private lemma half_mem_interior_signedCubeHull (k : ℕ) :
    WithLp.toLp 2 (fun _ : Fin k ↦ (1 / 2 : ℝ)) ∈ interior (signedCubeHull k) := by
  let c₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  refine mem_interior.mpr ⟨Metric.ball c₀ (1 / 4), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  intro y hy
  refine unitCube_subset_signedCubeHull k (mem_unitCube.mpr fun j ↦ ?_)
  have hj : |y j - 1 / 2| ≤ ‖y - c₀‖ := by simpa [c₀] using PiLp.norm_apply_le (y - c₀) j
  obtain ⟨hl, hu⟩ := abs_lt.mp (hj.trans_lt (by simpa [dist_eq_norm] using hy))
  exact ⟨by linarith, by linarith⟩

/-- `signedCubeHull k` has nonempty interior in `EuclideanSpace ℝ (Fin k)`. -/
theorem interior_signedCubeHull_nonempty (k : ℕ) :
    (interior (signedCubeHull k)).Nonempty :=
  ⟨_, half_mem_interior_signedCubeHull k⟩

/-- Centred sublevel ellipsoid $E_A = \{x \in \mathbb R^k : x^{\mathsf T} A x \le b_A\}$. -/
def quadFormEllipsoid {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ cubeQuadMax A}

/-- Definitional equation for `quadFormEllipsoid`. -/
theorem quadFormEllipsoid_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    quadFormEllipsoid A = {x | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ cubeQuadMax A} := by
  rw [quadFormEllipsoid]

/-- Membership characterization for `quadFormEllipsoid A`. -/
@[simp, grind =] theorem mem_quadFormEllipsoid {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ quadFormEllipsoid A ↔ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ cubeQuadMax A := by
  rw [quadFormEllipsoid_def]; rfl

private lemma symm_quadForm_bilinear {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm)
    (x y : Fin k → ℝ) : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

private lemma convex_quadForm_sublevel {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).ofLp ⬝ᵥ (A *ᵥ (a • x + b • y).ofLp) ≤ r
  have hx' : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r := hx
  have hy' : y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ≤ r := hy
  have hsymm : A.IsSymm := hA.isHermitian
  have hexp :
      (a • x + b • y).ofLp ⬝ᵥ (A *ᵥ (a • x + b • y).ofLp) =
        a * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) -
          a * b * ((x - y).ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp)) := by
    change (a • x.ofLp + b • y.ofLp) ⬝ᵥ (A *ᵥ (a • x.ofLp + b • y.ofLp)) =
      a * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) -
        a * b * ((x.ofLp - y.ofLp) ⬝ᵥ (A *ᵥ (x.ofLp - y.ofLp)))
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      smul_eq_mul, symm_quadForm_bilinear hsymm x.ofLp y.ofLp]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  have hab_nn : 0 ≤ a * b * ((x - y).ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp)) :=
    mul_nonneg (mul_nonneg ha hb) (hA.dotProduct_mulVec_nonneg _)
  have hax : a * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) ≤ a * r := mul_le_mul_of_nonneg_left hx' ha
  have hby : b * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) ≤ b * r := mul_le_mul_of_nonneg_left hy' hb
  have har_br : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  rw [hexp]; linarith

/-- For every positive semidefinite `A`, `quadFormEllipsoid A` contains `signedCubeHull k`. -/
theorem signedCubeHull_subset_quadFormEllipsoid {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) : signedCubeHull k ⊆ quadFormEllipsoid A := by
  rw [signedCubeHull_def, quadFormEllipsoid_def]
  refine convexHull_min ?_ (convex_quadForm_sublevel hA (cubeQuadMax A))
  rintro u (hu | hu)
  · exact quadForm_le_cubeQuadMax A hu
  · change u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ cubeQuadMax A
    have hneg : -u ∈ unitCube k := mem_unitCube.mpr fun j ↦ by
      obtain ⟨h0, h1⟩ := mem_negUnitCube.mp hu j
      exact ⟨by simp; linarith, by simp; linarith⟩
    have heq : (-u).ofLp ⬝ᵥ (A *ᵥ (-u).ofLp) = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      change (-u.ofLp) ⬝ᵥ (A *ᵥ (-u.ofLp)) = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    exact heq ▸ quadForm_le_cubeQuadMax A hneg

/-- Volume of the centred enclosing ellipsoid $E_A$:
$\mathrm{vol}(E_A) = \frac{\pi^{k/2}}{\Gamma(k/2 + 1)} \frac{b_A^{k/2}}{\sqrt{\det A}}$. -/
theorem volume_real_quadFormEllipsoid {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    volume.real (quadFormEllipsoid A) =
      (Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1)) *
        (cubeQuadMax A) ^ ((k : ℝ) / 2) / √A.det := by
  rw [quadFormEllipsoid_def]
  exact volume_real_quadForm_le hk hA (cubeQuadMax_pos hk hA).le

/-- Exact inverse-power relation between $\mathrm{vol}(E_A)$ and $C(A)^k$ for `1 ≤ k` and positive
definite `A`. -/
theorem volume_real_quadFormEllipsoid_eq_div_quadFormConst_pow {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    volume.real (quadFormEllipsoid A) =
      ((2 * (k : ℝ)) ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1)) /
        (quadFormConst A) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  have h2k_pos : 0 < 2 * (k : ℝ) := by positivity
  have hpow_const :
      (quadFormConst A) ^ k =
        (2 * (k : ℝ)) ^ ((k : ℝ) / 2) / Real.pi ^ ((k : ℝ) / 2) * √A.det /
          (cubeQuadMax A) ^ ((k : ℝ) / 2) := by
    rw [quadFormConst_def, div_pow, mul_pow,
      ← Real.rpow_natCast (Real.sqrt (2 * (k : ℝ) / Real.pi)) k,
      Real.sqrt_eq_rpow (2 * (k : ℝ) / Real.pi),
      ← Real.rpow_mul (div_nonneg h2k_pos.le Real.pi_pos.le),
      Real.div_rpow h2k_pos.le Real.pi_pos.le,
      ← Real.rpow_natCast (A.det ^ _) k, ← Real.rpow_mul hA.det_pos.le,
      show 1 / (2 * (k : ℝ)) * (k : ℝ) = 1 / 2 by field_simp [hk_pos.ne'],
      ← Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (Real.sqrt (cubeQuadMax A)) k,
      Real.sqrt_eq_rpow (cubeQuadMax A), ← Real.rpow_mul hb_pos.le]
    ring_nf
  rw [volume_real_quadFormEllipsoid hk hA, hpow_const]
  have hpi_ne : Real.pi ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2k_ne : (2 * (k : ℝ)) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2k_pos _).ne'
  have hgam_ne : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hb_ne : (cubeQuadMax A) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
  have hdet_ne : √A.det ≠ 0 := (Real.sqrt_pos.mpr hA.det_pos).ne'
  field_simp [hpi_ne, h2k_ne, hgam_ne, hb_ne, hdet_ne]

/-- Maximising `quadFormConst A` is equivalent to minimising `volume.real (quadFormEllipsoid A)`
over positive definite $k \times k$ real matrices (`1 ≤ k`). -/
theorem quadFormConst_le_iff_volume_real_quadFormEllipsoid_le {k : ℕ} (hk : 1 ≤ k)
    {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    quadFormConst A ≤ quadFormConst B ↔
      volume.real (quadFormEllipsoid B) ≤ volume.real (quadFormEllipsoid A) := by
  have hnum_pos : 0 < (2 * (k : ℝ)) ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hk)) _)
      (Real.Gamma_pos_of_pos (by positivity))
  have hCA_pos : 0 < quadFormConst A := quadFormConst_pos hk hA
  have hCB_pos : 0 < quadFormConst B := quadFormConst_pos hk hB
  rw [volume_real_quadFormEllipsoid_eq_div_quadFormConst_pow hk hA,
    volume_real_quadFormEllipsoid_eq_div_quadFormConst_pow hk hB,
    div_le_div_iff_of_pos_left hnum_pos (pow_pos hCB_pos k) (pow_pos hCA_pos k),
    pow_le_pow_iff_left₀ hCA_pos.le hCB_pos.le (by omega)]

/-- Minimum-volume property of $E_H$: for `1 ≤ k` and every positive definite `A`,
$\mathrm{vol}(E_H) \le \mathrm{vol}(E_A)$. -/
theorem volume_real_quadFormEllipsoid_optimalMatrix_le {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    volume.real (quadFormEllipsoid (optimalMatrix k)) ≤
      volume.real (quadFormEllipsoid A) :=
  (quadFormConst_le_iff_volume_real_quadFormEllipsoid_le hk hA (optimalMatrix_posDef k)).mp
    ((quadFormConst_le_gaussianBoundConst hk hA).trans_eq (quadFormConst_optimalMatrix hk).symm)

/-- Centre-shifting reduction: if a general ellipsoid $\{x : (x - c)^{\mathsf T} A (x - c) \le 1\}$
contains the symmetric body `signedCubeHull k` (`1 ≤ k`, `A.PosDef`), then
(1) $x^{\mathsf T} A x \le 1 - c^{\mathsf T} A c$ on `signedCubeHull k`,
(2) $1 - c^{\mathsf T} A c > 0$ from nonemptiness of `interior (signedCubeHull k)`, and
(3) the centred containing ellipsoid $\{x : x^{\mathsf T} A x \le 1 - c^{\mathsf T} A c\}$ has
volume at least $\mathrm{vol}(E_H)$ and at most the volume of the shifted ellipsoid. -/
theorem shifted_ellipsoid_reduction {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ (Fin k))
    (hK : signedCubeHull k ⊆
      {x : EuclideanSpace ℝ (Fin k) | (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1}) :
    (∀ x ∈ signedCubeHull k, x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp)) ∧
      0 < 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp) ∧
      volume.real (quadFormEllipsoid (optimalMatrix k)) ≤
        volume.real {x : EuclideanSpace ℝ (Fin k) |
          x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp)} ∧
      volume.real {x : EuclideanSpace ℝ (Fin k) |
          x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp)} ≤
        volume.real {x : EuclideanSpace ℝ (Fin k) |
          (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1} := by
  have hsymm : A.IsSymm := hA.isHermitian
  have hcenter : ∀ x ∈ signedCubeHull k,
      x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp) := by
    intro x hx
    have h1 : (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1 := hK hx
    have h2 : (-x - c).ofLp ⬝ᵥ (A *ᵥ (-x - c).ofLp) ≤ 1 := hK (neg_mem_signedCubeHull hx)
    have hsum :
        (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) + (-x - c).ofLp ⬝ᵥ (A *ᵥ (-x - c).ofLp) =
          2 * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + 2 * (c.ofLp ⬝ᵥ (A *ᵥ c.ofLp)) := by
      change (x.ofLp - c.ofLp) ⬝ᵥ (A *ᵥ (x.ofLp - c.ofLp)) +
          (-x.ofLp - c.ofLp) ⬝ᵥ (A *ᵥ (-x.ofLp - c.ofLp)) =
        2 * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + 2 * (c.ofLp ⬝ᵥ (A *ᵥ c.ofLp))
      simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, sub_dotProduct, dotProduct_sub,
        neg_dotProduct, dotProduct_neg, symm_quadForm_bilinear hsymm c.ofLp x.ofLp]
      ring
    linarith
  have hr_pos : 0 < 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp) := by
    let c₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    have hc₀_ne : c₀.ofLp ≠ 0 := fun h0 ↦ by simpa [c₀] using congrFun h0 ⟨0, hk⟩
    exact (hA.dotProduct_mulVec_pos hc₀_ne).trans_le
      (hcenter c₀ (interior_subset (half_mem_interior_signedCubeHull k)))
  let r : ℝ := 1 - c.ofLp ⬝ᵥ (A *ᵥ c.ofLp)
  have hb_le_r : cubeQuadMax A ≤ r :=
    cubeQuadMax_le_iff.mpr fun u hu ↦ hcenter u (unitCube_subset_signedCubeHull k hu)
  have hr_le_one : r ≤ 1 := by
    have hc_nn : 0 ≤ c.ofLp ⬝ᵥ (A *ᵥ c.ofLp) := hA.posSemidef.dotProduct_mulVec_nonneg _
    dsimp [r]; linarith
  have hconst_nn : 0 ≤ Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1) :=
    div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le
  have hvol_EA_le :
      volume.real (quadFormEllipsoid A) ≤
        volume.real {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} := by
    rw [volume_real_quadFormEllipsoid hk hA, volume_real_quadForm_le hk hA hr_pos.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (cubeQuadMax_pos hk hA).le hb_le_r (by positivity)) hconst_nn)
      (Real.sqrt_nonneg _)
  have hshift_eq :
      volume.real {x : EuclideanSpace ℝ (Fin k) | (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1} =
        volume.real {y : EuclideanSpace ℝ (Fin k) | y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ≤ 1} := by
    have hpre :
        {x : EuclideanSpace ℝ (Fin k) | (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1} =
          (fun x : EuclideanSpace ℝ (Fin k) ↦ x + (-c)) ⁻¹'
            {y : EuclideanSpace ℝ (Fin k) | y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ≤ 1} := by
      ext x; simp [sub_eq_add_neg]
    rw [hpre, Measure.real, Measure.real, measure_preimage_add_right]
  have hvol_r_le_shift :
      volume.real {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} ≤
        volume.real {x : EuclideanSpace ℝ (Fin k) |
          (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1} := by
    rw [hshift_eq, volume_real_quadForm_le hk hA hr_pos.le,
      volume_real_quadForm_le hk hA zero_le_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr_pos.le hr_le_one (by positivity)) hconst_nn)
      (Real.sqrt_nonneg _)
  exact ⟨hcenter, hr_pos,
    (volume_real_quadFormEllipsoid_optimalMatrix_le hk hA).trans hvol_EA_le,
    hvol_r_le_shift⟩

/-- No shifted ellipsoid containing `signedCubeHull k` has smaller volume than $E_H$ (`1 ≤ k`). -/
theorem volume_real_quadFormEllipsoid_optimalMatrix_le_shifted {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (c : EuclideanSpace ℝ (Fin k))
    (hK : signedCubeHull k ⊆
      {x : EuclideanSpace ℝ (Fin k) | (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1}) :
    volume.real (quadFormEllipsoid (optimalMatrix k)) ≤
      volume.real {x : EuclideanSpace ℝ (Fin k) |
        (x - c).ofLp ⬝ᵥ (A *ᵥ (x - c).ofLp) ≤ 1} := by
  obtain ⟨_, _, h1, h2⟩ := shifted_ellipsoid_reduction hk hA c hK
  exact h1.trans h2

/-! ### 4. Zero-sum hyperplane projection and $A_k$ root-lattice Voronoi cell -/

/-- All-ones vector $\mathbf{1}_m \in \mathbb R^m$ in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
/-- Definitional equation for `onesVec`. -/
theorem onesVec_def (m : ℕ) : onesVec m = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rw [onesVec]
/-- Coordinate evaluation of `onesVec m`. -/
@[simp, grind =] theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := by rw [onesVec]
/-- Underlying function `(onesVec m).ofLp` of `onesVec m`. -/
@[simp, grind =] theorem ofLp_onesVec (m : ℕ) : (onesVec m).ofLp = fun _ ↦ (1 : ℝ) := by
  rw [onesVec]

private lemma inner_onesVec_left {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ⟪onesVec m, y⟫ = ∑ i : Fin m, y i := by rw [PiLp.inner_apply]; simp

private lemma norm_sq_onesVec (m : ℕ) : ‖onesVec m‖ ^ 2 = (m : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_left]; simp

/-- Zero-sum hyperplane $\mathbf{1}_{k+1}^{\perp} \subseteq \mathbb R^{k+1}$. -/
noncomputable def zeroSumHyperplane (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
  (ℝ ∙ onesVec (k + 1))ᗮ
/-- Definitional equation for `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (k : ℕ) : zeroSumHyperplane k = (ℝ ∙ onesVec (k + 1))ᗮ := by
  rw [zeroSumHyperplane]
/-- Membership characterization: $y \in \mathbf{1}_{k+1}^{\perp} \iff \sum_{i=0}^k y_i = 0$. -/
@[simp, grind =] theorem mem_zeroSumHyperplane {k : ℕ} {y : EuclideanSpace ℝ (Fin (k + 1))} :
    y ∈ zeroSumHyperplane k ↔ ∑ i : Fin (k + 1), y i = 0 := by
  rw [zeroSumHyperplane_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_onesVec_left]

/-- Orthogonal projection $P : \mathbb R^{k+1} \to \mathbb R^{k+1}$ onto `zeroSumHyperplane k`. -/
noncomputable def projZeroSum (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (zeroSumHyperplane k).starProjection
/-- Definitional equation for `projZeroSum`. -/
theorem projZeroSum_def (k : ℕ) : projZeroSum k = (zeroSumHyperplane k).starProjection := by
  rw [projZeroSum]
/-- Explicit projection formula $P y = y - \frac{\sum_i y_i}{k + 1}\mathbf{1}_{k+1}$. -/
theorem projZeroSum_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    projZeroSum k y = y - ((∑ i : Fin (k + 1), y i) / ((k : ℝ) + 1)) • onesVec (k + 1) := by
  rw [projZeroSum_def, zeroSumHyperplane_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, inner_onesVec_left, norm_sq_onesVec]; simp
/-- Every projected vector `projZeroSum k y` lies in `zeroSumHyperplane k`. -/
theorem projZeroSum_mem_zeroSumHyperplane (k : ℕ)
    (y : EuclideanSpace ℝ (Fin (k + 1))) : projZeroSum k y ∈ zeroSumHyperplane k := by
  rw [projZeroSum_def]; exact Submodule.starProjection_apply_mem _ y
/-- The coordinates of any projected vector `projZeroSum k y` sum to `0`. -/
@[simp, grind =] theorem sum_projZeroSum (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    ∑ i : Fin (k + 1), projZeroSum k y i = 0 :=
  mem_zeroSumHyperplane.mp (projZeroSum_mem_zeroSumHyperplane k y)
/-- `projZeroSum k` annihilates the all-ones vector `onesVec (k + 1)`. -/
@[simp, grind =] theorem projZeroSum_onesVec (k : ℕ) : projZeroSum k (onesVec (k + 1)) = 0 := by
  rw [projZeroSum_def, zeroSumHyperplane_def]
  exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero _
/-- `projZeroSum k` fixes every vector in `zeroSumHyperplane k`. -/
theorem projZeroSum_eq_self_of_mem {k : ℕ} {y : EuclideanSpace ℝ (Fin (k + 1))}
    (hy : y ∈ zeroSumHyperplane k) : projZeroSum k y = y := by
  rw [projZeroSum_def]; exact Submodule.starProjection_eq_self_iff.mpr hy

private noncomputable def snocZeroLinear (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Canonical linear lift $L : \mathbb R^k \to \mathbf{1}_{k+1}^{\perp}$, $L x = P(x, 0)$. -/
noncomputable def hyperplaneLift (k : ℕ) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] zeroSumHyperplane k :=
  (zeroSumHyperplane k).orthogonalProjectionOnto.toLinearMap.comp (snocZeroLinear k)
/-- Definitional equation for `hyperplaneLift`. -/
theorem hyperplaneLift_def (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    hyperplaneLift k x =
      (zeroSumHyperplane k).orthogonalProjectionOnto (WithLp.toLp 2 (Fin.snoc x.ofLp 0)) := by
  rw [hyperplaneLift]; rfl
/-- Ambient vector identity `(hyperplaneLift k x : EuclideanSpace ℝ (Fin (k + 1))) = P(x, 0)`. -/
@[simp, grind =] theorem coe_hyperplaneLift (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    (hyperplaneLift k x : EuclideanSpace ℝ (Fin (k + 1))) =
      projZeroSum k (WithLp.toLp 2 (Fin.snoc x.ofLp 0)) := by
  rw [hyperplaneLift_def, Submodule.coe_orthogonalProjectionOnto_apply, projZeroSum_def]

private lemma coe_hyperplaneLift_apply_castSucc {k : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (j : Fin k) :
    (hyperplaneLift k x : EuclideanSpace ℝ (Fin (k + 1))) (Fin.castSucc j) =
      x j - (∑ m : Fin k, x m) / ((k : ℝ) + 1) := by
  rw [coe_hyperplaneLift, projZeroSum_apply, PiLp.sub_apply, PiLp.smul_apply, onesVec_apply,
    smul_eq_mul, mul_one, Fin.sum_univ_castSucc]; simp

private lemma coe_hyperplaneLift_apply_last {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    (hyperplaneLift k x : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
      -((∑ m : Fin k, x m) / ((k : ℝ) + 1)) := by
  rw [coe_hyperplaneLift, projZeroSum_apply, PiLp.sub_apply, PiLp.smul_apply, onesVec_apply,
    smul_eq_mul, mul_one, Fin.sum_univ_castSucc]; simp

/-- Full inner-product decomposition
$(L x) \cdot (L y) = x \cdot y - \frac{(\sum_i x_i)(\sum_i y_i)}{k + 1} = x^{\mathsf T} H y$. -/
theorem inner_hyperplaneLift {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪hyperplaneLift k x, hyperplaneLift k y⟫ =
      x.ofLp ⬝ᵥ y.ofLp - (∑ i : Fin k, x i) * (∑ i : Fin k, y i) / ((k : ℝ) + 1) ∧
    ⟪hyperplaneLift k x, hyperplaneLift k y⟫ = x.ofLp ⬝ᵥ (optimalMatrix k *ᵥ y.ofLp) := by
  let x' : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  let y' : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Fin.snoc y.ofLp 0)
  have horth : ⟪projZeroSum k x', y' - projZeroSum k y'⟫ = 0 := by
    rw [real_inner_comm, projZeroSum_def]
    exact Submodule.starProjection_inner_eq_zero y' _ (projZeroSum_mem_zeroSumHyperplane k x')
  have h1 : ⟪hyperplaneLift k x, hyperplaneLift k y⟫ =
      x.ofLp ⬝ᵥ y.ofLp - (∑ i : Fin k, x i) * (∑ i : Fin k, y i) / ((k : ℝ) + 1) := by
    change ⟪(hyperplaneLift k x : EuclideanSpace ℝ (Fin (k + 1))),
      (hyperplaneLift k y : EuclideanSpace ℝ (Fin (k + 1)))⟫ = _
    rw [coe_hyperplaneLift, coe_hyperplaneLift]
    change ⟪projZeroSum k x', projZeroSum k y'⟫ = _
    have heq : ⟪projZeroSum k x', projZeroSum k y'⟫ = ⟪projZeroSum k x', y'⟫ := by
      have := inner_sub_right (𝕜 := ℝ) (projZeroSum k x') y' (projZeroSum k y'); linarith
    rw [heq, projZeroSum_apply, inner_sub_left, inner_smul_left, inner_onesVec_left]
    have hxy : ⟪x', y'⟫ = x.ofLp ⬝ᵥ y.ofLp := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [x', y', dotProduct, mul_comm]
    have hsx : ∑ i : Fin (k + 1), x' i = ∑ i : Fin k, x i := by
      rw [Fin.sum_univ_castSucc]; simp [x']
    have hsy : ∑ i : Fin (k + 1), y' i = ∑ i : Fin k, y i := by
      rw [Fin.sum_univ_castSucc]; simp [y']
    rw [hxy, hsx, hsy]; simp [div_mul_eq_mul_div]
  refine ⟨h1, h1.trans ?_⟩
  simp only [dotProduct, Matrix.mulVec, optimalMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul]
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, div_eq_inv_mul]; ring

/-- Pullback identity $\langle L x, L y \rangle = x^{\mathsf T} H y$. -/
theorem inner_hyperplaneLift_eq_quadForm {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪hyperplaneLift k x, hyperplaneLift k y⟫ = x.ofLp ⬝ᵥ (optimalMatrix k *ᵥ y.ofLp) :=
  (inner_hyperplaneLift x y).2

/-- Squared-norm identity $\|L x\|_2^2 = x^{\mathsf T} H x$. -/
theorem norm_sq_hyperplaneLift {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖hyperplaneLift k x‖ ^ 2 = x.ofLp ⬝ᵥ (optimalMatrix k *ᵥ x.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, inner_hyperplaneLift_eq_quadForm]

/-- Linear isomorphism $L : \mathbb R^k \simeq_{\mathbb R} \mathbf{1}_{k+1}^{\perp}$ onto
`zeroSumHyperplane k`. -/
noncomputable def hyperplaneLiftEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] zeroSumHyperplane k :=
  LinearEquiv.ofLinearMap (hyperplaneLift k)
    { toFun := fun y ↦ WithLp.toLp 2 fun j ↦ y.val (Fin.castSucc j) - y.val (Fin.last k)
      map_add' := fun _ _ ↦ by ext j; simp; ring
      map_smul' := fun _ _ ↦ by ext j; simp; ring }
    (LinearMap.ext fun y ↦ by
      apply Subtype.ext
      have hy0 : ∑ i : Fin (k + 1), y.val i = 0 := mem_zeroSumHyperplane.mp y.2
      rw [Fin.sum_univ_castSucc] at hy0
      have hsum_x : ∑ j : Fin k, (y.val (Fin.castSucc j) - y.val (Fin.last k)) =
          -(((k : ℝ) + 1) * y.val (Fin.last k)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; linarith
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          coe_hyperplaneLift_apply_last]
        change -((∑ j : Fin k, (y.val (Fin.castSucc j) - y.val (Fin.last k))) /
          ((k : ℝ) + 1)) = y.val (Fin.last k)
        rw [hsum_x]; field_simp [hk1_ne]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          coe_hyperplaneLift_apply_castSucc]
        change (y.val (Fin.castSucc j) - y.val (Fin.last k)) -
          (∑ m : Fin k, (y.val (Fin.castSucc m) - y.val (Fin.last k))) / ((k : ℝ) + 1) =
            y.val (Fin.castSucc j)
        rw [hsum_x]; field_simp [hk1_ne]; ring)
    (LinearMap.ext fun x ↦ by
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        coe_hyperplaneLift_apply_castSucc, coe_hyperplaneLift_apply_last]
      change (x j - (∑ m : Fin k, x m) / ((k : ℝ) + 1)) -
        -((∑ m : Fin k, x m) / ((k : ℝ) + 1)) = x j; ring)

/-- `hyperplaneLift k` is a bijection onto `zeroSumHyperplane k`. -/
theorem bijective_hyperplaneLift (k : ℕ) : Function.Bijective (hyperplaneLift k) :=
  (hyperplaneLiftEquiv k).bijective

/-- Centred unit hypercube $[-1/2, 1/2]^m$ inside `EuclideanSpace ℝ (Fin m)`. -/
def centeredHalfCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ i, y i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
/-- Definitional equation for `centeredHalfCube`. -/
theorem centeredHalfCube_def (m : ℕ) :
    centeredHalfCube m = {y | ∀ i, y i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  rw [centeredHalfCube]
/-- Membership characterization for `centeredHalfCube m`. -/
@[simp, grind =] theorem mem_centeredHalfCube {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ centeredHalfCube m ↔ ∀ i, y i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [centeredHalfCube_def]; rfl

private lemma convex_unitCube (m : ℕ) : Convex ℝ (unitCube m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube] at hx hy ⊢; intro i
  obtain ⟨hx0, hx1⟩ := hx i; obtain ⟨hy0, hy1⟩ := hy i
  exact ⟨by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith,
    by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith⟩

/-- Projected-cube identity $L K = P[0, 1]^{k+1}$ inside $\mathbb R^{k+1}$. -/
theorem image_hyperplaneLift_signedCubeHull (k : ℕ) :
    Subtype.val '' (hyperplaneLift k '' signedCubeHull k) =
      projZeroSum k '' unitCube (k + 1) := by
  apply Set.Subset.antisymm
  · let f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      (zeroSumHyperplane k).subtype.comp (hyperplaneLift k)
    have hf_img :
        Subtype.val '' (hyperplaneLift k '' signedCubeHull k) = f '' signedCubeHull k := by
      rw [← Set.image_comp]; rfl
    have hP_img : projZeroSum k '' unitCube (k + 1) =
        (projZeroSum k).toLinearMap '' unitCube (k + 1) := rfl
    rw [hf_img, hP_img, signedCubeHull_def, LinearMap.image_convexHull]
    refine convexHull_min ?_ ((convex_unitCube (k + 1)).linear_image _)
    rintro _ ⟨u, hu | hu, rfl⟩
    · refine ⟨WithLp.toLp 2 (Fin.snoc u.ofLp 0), mem_unitCube.mpr fun i ↦ ?_, by simp [f]⟩
      refine Fin.lastCases (by simp) (fun j ↦ by simpa using mem_unitCube.mp hu j) i
    · let w : EuclideanSpace ℝ (Fin (k + 1)) :=
        WithLp.toLp 2 (Fin.snoc u.ofLp 0) + onesVec (k + 1)
      refine ⟨w, mem_unitCube.mpr fun i ↦ ?_, by simp [f, w, map_add]⟩
      refine Fin.lastCases (by simp [w]) (fun j ↦ ?_) i
      obtain ⟨h0, h1⟩ := mem_negUnitCube.mp hu j
      exact ⟨by simp [w]; linarith, by simp [w]; linarith⟩
  · rintro _ ⟨w, hw, rfl⟩
    let t : ℝ := w (Fin.last k)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := mem_unitCube.mp hw (Fin.last k)
    let a : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ w (Fin.castSucc j))
    let b : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ w (Fin.castSucc j) - 1)
    have ha : a ∈ signedCubeHull k :=
      unitCube_subset_signedCubeHull k (mem_unitCube.mpr fun j ↦ mem_unitCube.mp hw _)
    have hb : b ∈ signedCubeHull k :=
      negUnitCube_subset_signedCubeHull k (mem_negUnitCube.mpr fun j ↦ by
        obtain ⟨h0, h1⟩ := mem_unitCube.mp hw (Fin.castSucc j)
        exact ⟨by simp [b]; linarith, by simp [b]; linarith⟩)
    let x : EuclideanSpace ℝ (Fin k) := (1 - t) • a + t • b
    have hx : x ∈ signedCubeHull k :=
      (convex_signedCubeHull k) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    refine ⟨hyperplaneLift k x, ⟨x, hx, rfl⟩, ?_⟩
    have hsnoc : WithLp.toLp 2 (Fin.snoc x.ofLp 0) = w - t • onesVec (k + 1) := by
      ext i; refine Fin.lastCases (by simp [t]) (fun j ↦ by simp [x, a, b]; ring) i
    rw [coe_hyperplaneLift, hsnoc, map_sub, map_smul, projZeroSum_onesVec, smul_zero, sub_zero]

/-- Centred-cube shift identity $P[0, 1]^{k+1} = P[-1/2, 1/2]^{k+1}$. -/
theorem image_projZeroSum_unitCube_eq_centeredHalfCube (k : ℕ) :
    projZeroSum k '' unitCube (k + 1) = projZeroSum k '' centeredHalfCube (k + 1) := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - (1 / 2 : ℝ) • onesVec (k + 1), mem_centeredHalfCube.mpr fun i ↦ ?_,
      by rw [map_sub, map_smul, projZeroSum_onesVec, smul_zero, sub_zero]⟩
    obtain ⟨h0, h1⟩ := mem_unitCube.mp hw i; exact ⟨by simp; linarith, by simp; linarith⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u + (1 / 2 : ℝ) • onesVec (k + 1), mem_unitCube.mpr fun i ↦ ?_,
      by rw [map_add, map_smul, projZeroSum_onesVec, smul_zero, add_zero]⟩
    obtain ⟨h0, h1⟩ := mem_centeredHalfCube.mp hu i; exact ⟨by simp; linarith, by simp; linarith⟩

/-- Under `hyperplaneLift k`, the optimal ellipsoid $E_H$ maps onto the closed Euclidean ball of
radius $\sqrt{b_H}$ in `zeroSumHyperplane k`. -/
theorem image_hyperplaneLift_quadFormEllipsoid (k : ℕ) :
    hyperplaneLift k '' quadFormEllipsoid (optimalMatrix k) =
      Metric.closedBall (0 : zeroSumHyperplane k) √(cubeQuadMax (optimalMatrix k)) := by
  have hb_nn : 0 ≤ cubeQuadMax (optimalMatrix k) := by
    have h0 := quadForm_le_cubeQuadMax (optimalMatrix k)
      (mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩ : (0 : EuclideanSpace ℝ (Fin k)) ∈ unitCube k)
    simpa using h0
  ext y; rw [Metric.mem_closedBall, dist_zero_right]; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_quadFormEllipsoid, ← norm_sq_hyperplaneLift] at hx; exact Real.le_sqrt_of_sq_le hx
  · intro hy
    refine ⟨(hyperplaneLiftEquiv k).symm y, ?_, (hyperplaneLiftEquiv k).apply_symm_apply y⟩
    have hLy : hyperplaneLift k ((hyperplaneLiftEquiv k).symm y) = y :=
      (hyperplaneLiftEquiv k).apply_symm_apply y
    rw [mem_quadFormEllipsoid, ← norm_sq_hyperplaneLift, hLy]
    have hsq := (sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _)).mpr hy
    rwa [Real.sq_sqrt hb_nn] at hsq

/-- Root lattice $A_k = \mathbb Z^{k+1} \cap \mathbf{1}_{k+1}^{\perp}$ as a $\mathbb Z$-submodule
of `zeroSumHyperplane k`. -/
noncomputable def rootLatticeA (k : ℕ) : Submodule ℤ (zeroSumHyperplane k) :=
  (ZLattice.stdEuclideanLattice (k + 1)).comap ((zeroSumHyperplane k).subtype.restrictScalars ℤ)
/-- Definitional equation for `rootLatticeA`. -/
theorem rootLatticeA_def (k : ℕ) : rootLatticeA k =
    (ZLattice.stdEuclideanLattice (k + 1)).comap
      ((zeroSumHyperplane k).subtype.restrictScalars ℤ) := by rw [rootLatticeA]
/-- Membership characterization for `rootLatticeA k`: all ambient coordinates are integers. -/
@[simp, grind =] theorem mem_rootLatticeA {k : ℕ} {z : zeroSumHyperplane k} :
    z ∈ rootLatticeA k ↔ ∀ i : Fin (k + 1), ∃ m : ℤ, z.val i = m := by
  rw [rootLatticeA_def, Submodule.mem_comap, ZLattice.mem_stdEuclideanLattice_iff]; rfl
/-- Ambient set identity $A_k = \mathbb Z^{k+1} \cap \mathbf{1}_{k+1}^{\perp}$. -/
theorem image_coe_rootLatticeA (k : ℕ) :
    Subtype.val '' (rootLatticeA k : Set (zeroSumHyperplane k)) =
      (ZLattice.stdEuclideanLattice (k + 1) : Set (EuclideanSpace ℝ (Fin (k + 1)))) ∩
        (zeroSumHyperplane k : Set (EuclideanSpace ℝ (Fin (k + 1)))) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ZLattice.mem_stdEuclideanLattice_iff.mpr (mem_rootLatticeA.mp hz), z.2⟩
  · rintro ⟨hZ, hH⟩
    exact ⟨⟨w, hH⟩, mem_rootLatticeA.mpr (ZLattice.mem_stdEuclideanLattice_iff.mp hZ), rfl⟩

/-- The closed Voronoi cell of the root lattice $A_k$ in `zeroSumHyperplane k` coincides with the
projected body `hyperplaneLift k '' signedCubeHull k`. -/
theorem voronoiCell_rootLatticeA (k : ℕ) :
    ZLattice.voronoiCell (rootLatticeA k) = hyperplaneLift k '' signedCubeHull k := by
  have hhalf : Subtype.val '' (hyperplaneLift k '' signedCubeHull k) =
      projZeroSum k '' centeredHalfCube (k + 1) :=
    (image_hyperplaneLift_signedCubeHull k).trans
      (image_projZeroSum_unitCube_eq_centeredHalfCube k)
  ext y; rw [ZLattice.voronoiCell_def, Metric.mem_voronoiCell_iff]; constructor
  · intro hy
    have hdiff : ∀ i j : Fin (k + 1), y.val i - y.val j ≤ 1 := by
      intro i j; by_cases hij : i = j
      · subst hij; linarith
      · have hij' : i ≠ j := hij
        let v : EuclideanSpace ℝ (Fin (k + 1)) :=
          EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
        have hvH : v ∈ zeroSumHyperplane k := by
          rw [mem_zeroSumHyperplane]; simp [v, Finset.sum_sub_distrib]
        have hvA : (⟨v, hvH⟩ : zeroSumHyperplane k) ∈ rootLatticeA k := by
          rw [mem_rootLatticeA]; intro l
          by_cases hli : l = i
          · subst hli; exact ⟨1, by simp [v, hij']⟩
          · by_cases hlj : l = j
            · subst hlj; exact ⟨-1, by simp [v, hli]⟩
            · exact ⟨0, by simp [v, hli, hlj]⟩
        have hbis := Metric.mem_bisectorHalfSpace_iff.mp
          (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp (hy ⟨v, hvH⟩ hvA))
        have hinner : ⟪y, (⟨v, hvH⟩ : zeroSumHyperplane k)⟫ = y.val i - y.val j := by
          change ⟪y.val, v⟫ = _; simp [v, inner_sub_right, EuclideanSpace.inner_single_right]
        have hnorm : ‖(⟨v, hvH⟩ : zeroSumHyperplane k)‖ ^ 2 = 2 := by
          rw [← real_inner_self_eq_norm_sq]; change ⟪v, v⟫ = 2
          dsimp only [v]
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
          simp [EuclideanSpace.inner_single_right, hij', hij'.symm]; norm_num
        simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, hinner, hnorm] at hbis; linarith
    let ymax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.val i)
    let ymin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y.val i)
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ y.val i)
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ y.val i)
    have hgap : ymax - ymin ≤ 1 := by dsimp [ymax, ymin]; rw [himax, himin]; exact hdiff imax imin
    let c : ℝ := (ymax + ymin) / 2
    let u : EuclideanSpace ℝ (Fin (k + 1)) := y.val - c • onesVec (k + 1)
    have hu_mem : u ∈ centeredHalfCube (k + 1) := mem_centeredHalfCube.mpr fun i ↦ by
      have h1 : y.val i ≤ ymax := Finset.le_sup' (fun l ↦ y.val l) (Finset.mem_univ i)
      have h2 : ymin ≤ y.val i := Finset.inf'_le (fun l ↦ y.val l) (Finset.mem_univ i)
      exact ⟨by simp [u, c]; linarith, by simp [u, c]; linarith⟩
    have hproj_u : projZeroSum k u = y.val := by
      rw [map_sub, map_smul, projZeroSum_onesVec, smul_zero, sub_zero,
        projZeroSum_eq_self_of_mem y.2]
    have hcoe_mem : y.val ∈ Subtype.val '' (hyperplaneLift k '' signedCubeHull k) := by
      rw [hhalf]; exact ⟨u, hu_mem, hproj_u⟩
    rcases hcoe_mem with ⟨y', hy', hy'_eq⟩; exact Subtype.ext hy'_eq ▸ hy'
  · intro hy z hz
    have hcoe_mem : y.val ∈ projZeroSum k '' centeredHalfCube (k + 1) := by
      rw [← hhalf]; exact ⟨y, hy, rfl⟩
    rcases hcoe_mem with ⟨u, hu, hu_eq⟩
    refine Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mpr
      (Metric.mem_bisectorHalfSpace_iff.mpr ?_)
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hinner_eq : ⟪y, z⟫ = ∑ i : Fin (k + 1), z.val i * u i := by
      change ⟪y.val, z.val⟫ = _
      rw [← hu_eq, projZeroSum_apply, inner_sub_left, inner_smul_left, inner_onesVec_left,
        mem_zeroSumHyperplane.mp z.2, mul_zero, sub_zero, PiLp.inner_apply]; simp
    have hnorm_z : ‖z‖ ^ 2 = ∑ i : Fin (k + 1), (z.val i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; change ⟪z.val, z.val⟫ = _
      rw [PiLp.inner_apply]; simp [sq]
    have hterm : ∀ i : Fin (k + 1), 2 * (z.val i * u i) ≤ (z.val i) ^ 2 := by
      intro i
      obtain ⟨m, hm⟩ := mem_rootLatticeA.mp hz i
      obtain ⟨hu0, hu1⟩ := mem_centeredHalfCube.mp hu i
      have habs_u : |u i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_m : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
        rcases eq_or_ne m 0 with rfl | hm_ne
        · simp
        · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          nlinarith [sq_abs (m : ℝ)]
      have hmul_le : (m : ℝ) * u i ≤ (1 / 2 : ℝ) * |(m : ℝ)| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul_of_nonneg_left habs_u (abs_nonneg _)).trans_eq (mul_comm _ _)))
      rw [hm]; linarith
    rw [hinner_eq, hnorm_z, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i

end Papers.arxiv_2610_26970
