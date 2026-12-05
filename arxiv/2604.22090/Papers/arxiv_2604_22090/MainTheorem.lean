module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Diameter-Ramsey triangles
   below the $135^\circ$ threshold", arXiv:2604.22090, https://arxiv.org/abs/2604.22090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiameterRamsey
public import Papers.arxiv_2604_22090.AngularCondition
public import Papers.arxiv_2604_22090.BinaryTreeRepresentation
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem, Sharp Threshold, and Refutation of the Corsten–Frankl Simplex Conjecture

This module formalizes Sections 4 and 5 of Yaping Mao, *Diameter-Ramsey triangles below the
$135^\circ$ threshold* (`arXiv:2604.22090`), assembling the weighted `k`-subset model, the finite
binary-tree representation, the angular disk condition, and hypergraph Ramsey theory to prove the
main diameter-Ramsey theorem and its consequences under standard Lean axioms.

## Main results

* `Papers.arxiv_2604_22090.isDiameterRamsey_of_maxTriangleAngle_lt` (Theorem 1.2): every
  non-degenerate Euclidean triangle whose largest interior angle is strictly less than
  `3 * π / 4` (`135°`) is diameter-Ramsey (Definition 1.1).
* `Papers.arxiv_2604_22090.not_isDiameterRamsey_of_three_pi_div_four_lt` and
  `Papers.arxiv_2604_22090.cor_threshold` (Corollary 5.1): the sharp open-interval
  classification around `3 * π / 4` combining Theorem 1.2 with the Corsten–Frankl circumradius
  obstruction.
* `Papers.arxiv_2604_22090.IsObtuseTriangle`,
  `Papers.arxiv_2604_22090.isObtuse_and_isDiameterRamsey_of_mem_Ioo_torsor`, and
  `Papers.arxiv_2604_22090.isObtuse_and_isDiameterRamsey_of_mem_Ioo`
  (Corollary 5.2): every triangle with largest angle in `(π / 2, 3 * π / 4)`
  is obtuse, diameter-Ramsey, and has circumcenter outside its convex hull.
* `Papers.arxiv_2604_22090.obtuseBelow135Triangle`,
  `Papers.arxiv_2604_22090.exists_obtuse_isDiameterRamsey_triangle`,
  `Papers.arxiv_2604_22090.not_corstenFranklSimplexConjecture_dim_two`, and
  `Papers.arxiv_2604_22090.not_corstenFranklSimplexConjecture`: explicit planar witnesses and the
  refutation of Corsten and Frankl's simplex conjecture already in dimension `2`, together with
  witnesses `above135Triangle` (`> 135°`) and `endpoint135Triangle` (`= 135°`, Remark 5.3).

All declarations in this module are proved under standard Lean axioms.

Source correspondence: Definition 1.1 (lines 66–72), Theorem 1.2 (lines 78–80), Section 4
(lines 302–363), Corollary 5.1 (lines 369–383), Corollary 5.2 (lines 385–391), and Remark 5.3
(lines 393–395) of `arXiv:2604.22090`.
-/

public section

namespace Papers.arxiv_2604_22090

open scoped EuclideanGeometry

/-! ### Section 4: Proof of the main theorem -/

section MainTheorem

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma fin3_mem_triple {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (i : Fin 3) : i = i₀ ∨ i = i₁ ∨ i = i₂ := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i <;> simp_all

/-- Every non-degenerate triangle whose largest interior angle is strictly less than
`3 * π / 4` (`135°`) is diameter-Ramsey. -/
theorem isDiameterRamsey_of_maxTriangleAngle_lt (T : Affine.Triangle ℝ P)
    (hγ : maxTriangleAngle T < 3 * Real.pi / 4) :
    EuclideanGeometry.IsDiameterRamsey (Set.range T.points) := by
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, hdiam⟩ := exists_dist_eq_diam T
  let a := dist (T.points i₁) (T.points i₂)
  let b := dist (T.points i₀) (T.points i₂)
  let c := dist (T.points i₀) (T.points i₁)
  let L := c ^ 2 / 2
  let p := (c ^ 2 - b ^ 2) / 2
  let q := (c ^ 2 - a ^ 2) / 2
  have hc_nonneg : 0 ≤ c := dist_nonneg
  obtain ⟨hL_pos, hp_nonneg, hq_nonneg, -, -⟩ := angle_disk_params_bounds T h01 h02 h12 hdiam
  have hγ_opp : ∠ (T.points i₀) (T.points i₂) (T.points i₁) < 3 * Real.pi / 4 := by
    rw [angle_opposite_diam_eq_maxTriangleAngle T h01 h02 h12 hdiam]
    exact hγ
  have hdisk : p ^ 2 + q ^ 2 < L ^ 2 := (lem_angle_disk_lt T h01 h02 h12 hdiam).mp hγ_opp
  obtain ⟨k, hk_pos, α, Ω, hfinΩ, hlinΩ, A, B, C, hm_ge, hα_nonneg, hα_sq, hAB, hAC, hBC⟩ :=
    lem_tree_with_card_bound hL_pos hp_nonneg hq_nonneg hdisk
  let _instF : Fintype Ω := hfinΩ
  let _instL : LinearOrder Ω := hlinΩ
  refine EuclideanGeometry.isDiameterRamsey_range_of_forall_coloring T.independent.injective ?_
  intro r hr
  let _instNE : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let m : ℕ := Fintype.card Ω
  let n : ℕ := Finset.hypergraphRamsey k (fun _ : Fin r ↦ m)
  have hram : Finset.IsHypergraphRamsey k (Fin n) (fun _ : Fin r ↦ m) :=
    Finset.isHypergraphRamsey_hypergraphRamsey k (fun _ : Fin r ↦ m)
  have hm_le_n : m ≤ n := by
    obtain ⟨_, hle⟩ := Finset.exists_le_of_isHypergraphRamsey hram
    exact hle
  let R : Finset (EuclideanSpace ℝ (Fin n)) := weightedSubsetConfig α n
  have hRne : R.Nonempty := weightedSubsetConfig_nonempty α (by omega)
  have hdiamR :
      Metric.diam (R : Set (EuclideanSpace ℝ (Fin n))) = Metric.diam (Set.range T.points) := by
    rw [← hdiam, show dist (T.points i₀) (T.points i₁) = c from rfl,
      diam_weightedSubsetConfig hα_nonneg (hα_sq.symm ▸ hL_pos) (by omega), hα_sq]
    have h2L : 2 * L = c ^ 2 := by dsimp [L]; ring
    rw [h2L, Real.sqrt_sq hc_nonneg]
  refine ⟨n, R, hRne, hdiamR, fun colMap ↦ ?_⟩
  let c_hyp : {e : Finset (Fin n) // e.card = k} → Fin r := fun I ↦
    colMap ⟨weightedSubsetVec α I, weightedSubsetVec_mem_weightedSubsetConfig α I⟩
  obtain ⟨col, S, hScard, hmono⟩ := Finset.isHypergraphRamsey_iff.mp hram c_hyp
  let φ : Ω ↪o Fin n := orderEmbeddingOfFinsetCardEq S hScard
  let φA := mapKSubset φ.toEmbedding A
  let φB := mapKSubset φ.toEmbedding B
  let φC := mapKSubset φ.toEmbedding C
  let xA := weightedSubsetVec α φA
  let xB := weightedSubsetVec α φB
  let xC := weightedSubsetVec α φC
  have hxA_mem : xA ∈ R := weightedSubsetVec_mem_weightedSubsetConfig α φA
  have hxB_mem : xB ∈ R := weightedSubsetVec_mem_weightedSubsetConfig α φB
  have hxC_mem : xC ∈ R := weightedSubsetVec_mem_weightedSubsetConfig α φC
  have hmono_iff := Finset.isUniformMono_iff.mp hmono
  have hcolA : colMap ⟨xA, hxA_mem⟩ = col :=
    hmono_iff φA.1 φA.2 (mapKSubset_orderEmbeddingOfFinsetCardEq_subset S hScard A)
  have hcolB : colMap ⟨xB, hxB_mem⟩ = col :=
    hmono_iff φB.1 φB.2 (mapKSubset_orderEmbeddingOfFinsetCardEq_subset S hScard B)
  have hcolC : colMap ⟨xC, hxC_mem⟩ = col :=
    hmono_iff φC.1 φC.2 (mapKSubset_orderEmbeddingOfFinsetCardEq_subset S hScard C)
  have hdAB : dist xA xB = dist (T.points i₀) (T.points i₁) := by
    dsimp [xA, xB, φA, φB]
    rw [dist_weightedSubsetVec_map_orderEmbedding, hα_sq, hAB]
    have h2L : 2 * L - 2 * 0 = c ^ 2 := by dsimp [L]; ring
    rw [h2L, Real.sqrt_sq hc_nonneg]
  have hdAC : dist xA xC = dist (T.points i₀) (T.points i₂) := by
    dsimp [xA, xC, φA, φC]
    rw [dist_weightedSubsetVec_map_orderEmbedding, hα_sq, hAC]
    have h2Lp : 2 * L - 2 * p = b ^ 2 := by dsimp [L, p]; ring
    rw [h2Lp, Real.sqrt_sq dist_nonneg]
  have hdBC : dist xB xC = dist (T.points i₁) (T.points i₂) := by
    dsimp [xB, xC, φB, φC]
    rw [dist_weightedSubsetVec_map_orderEmbedding, hα_sq, hBC]
    have h2Lq : 2 * L - 2 * q = a ^ 2 := by dsimp [L, q]; ring
    rw [h2Lq, Real.sqrt_sq dist_nonneg]
  let f : Fin 3 → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if i = i₀ then xA else if i = i₁ then xB else xC
  have fi₀ : f i₀ = xA := by simp [f]
  have fi₁ : f i₁ = xB := by simp [f, h01.symm]
  have fi₂ : f i₂ = xC := by simp [f, h02.symm, h12.symm]
  have hf : ∀ i : Fin 3, f i ∈ R := by
    intro i
    rcases fin3_mem_triple h01 h02 h12 i with rfl | rfl | rfl
    · simpa [fi₀] using hxA_mem
    · simpa [fi₁] using hxB_mem
    · simpa [fi₂] using hxC_mem
  refine ⟨col, f, hf, ?_, ?_⟩
  · intro i
    rcases fin3_mem_triple h01 h02 h12 i with rfl | rfl | rfl
    · simpa [fi₀] using hcolA
    · simpa [fi₁] using hcolB
    · simpa [fi₂] using hcolC
  · intro i j
    rcases fin3_mem_triple h01 h02 h12 i with rfl | rfl | rfl <;>
      rcases fin3_mem_triple h01 h02 h12 j with rfl | rfl | rfl <;>
      simp only [fi₀, fi₁, fi₂, dist_self, hdAB, hdAC, hdBC]
    · rw [dist_comm xB xA, hdAB, dist_comm]
    · rw [dist_comm xC xA, hdAC, dist_comm]
    · rw [dist_comm xC xB, hdBC, dist_comm]

end MainTheorem

/-! ### Section 5: Sharp threshold at `135°`, obtuse triangles, and the simplex conjecture -/

section Consequences

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Every non-degenerate triangle whose largest interior angle is strictly greater than
`3 * π / 4` (`135°`) is not diameter-Ramsey. -/
theorem not_isDiameterRamsey_of_three_pi_div_four_lt (T : Affine.Triangle ℝ P)
    (hγ : 3 * Real.pi / 4 < maxTriangleAngle T) :
    ¬EuclideanGeometry.IsDiameterRamsey (Set.range T.points) :=
  T.not_isDiameterRamsey_of_circumradius_gt ((circumradius_gt_diam_div_sqrt_two_iff T).mp hγ)

/-- Sharp open-interval threshold at `3 * π / 4` (`135°`) for non-degenerate Euclidean triangles:
largest angle strictly below `3 * π / 4` implies diameter-Ramsey, whereas largest angle strictly
above `3 * π / 4` precludes diameter-Ramsey. -/
theorem cor_threshold (T : Affine.Triangle ℝ P) :
    (maxTriangleAngle T < 3 * Real.pi / 4 →
        EuclideanGeometry.IsDiameterRamsey (Set.range T.points)) ∧
      (3 * Real.pi / 4 < maxTriangleAngle T →
        ¬EuclideanGeometry.IsDiameterRamsey (Set.range T.points)) :=
  ⟨isDiameterRamsey_of_maxTriangleAngle_lt T, not_isDiameterRamsey_of_three_pi_div_four_lt T⟩

/-- A non-degenerate triangle is obtuse if its largest interior angle strictly exceeds `π / 2`. -/
def IsObtuseTriangle (T : Affine.Triangle ℝ P) : Prop :=
  Real.pi / 2 < maxTriangleAngle T

/-- Definitional expansion of `IsObtuseTriangle`. -/
theorem isObtuseTriangle_def (T : Affine.Triangle ℝ P) :
    IsObtuseTriangle T = (Real.pi / 2 < maxTriangleAngle T) := by rfl

/-- A non-degenerate triangle is obtuse if and only if some interior angle exceeds `π / 2`. -/
@[simp, grind =]
theorem isObtuseTriangle_iff {T : Affine.Triangle ℝ P} :
    IsObtuseTriangle T ↔ ∃ i : Fin 3, Real.pi / 2 < triangleAngle T i :=
  lt_maxTriangleAngle_iff

/-- Every triangle in a Euclidean affine space whose largest interior angle lies in
`(π / 2, 3 * π / 4)` is obtuse and diameter-Ramsey. -/
theorem isObtuse_and_isDiameterRamsey_of_mem_Ioo_torsor (T : Affine.Triangle ℝ P)
    (hγ : maxTriangleAngle T ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    IsObtuseTriangle T ∧ EuclideanGeometry.IsDiameterRamsey (Set.range T.points) :=
  ⟨hγ.1, isDiameterRamsey_of_maxTriangleAngle_lt T hγ.2⟩

/-- Every triangle in a real inner product space whose largest interior angle lies in
`(π / 2, 3 * π / 4)` is obtuse, is diameter-Ramsey, and has its circumcenter strictly outside
the convex hull of its vertices. -/
theorem isObtuse_and_isDiameterRamsey_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : Affine.Triangle ℝ E)
    (hγ : maxTriangleAngle T ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    IsObtuseTriangle T ∧
      EuclideanGeometry.IsDiameterRamsey (Set.range T.points) ∧
      T.circumcenter ∉ convexHull ℝ (Set.range T.points) := by
  refine ⟨hγ.1, isDiameterRamsey_of_maxTriangleAngle_lt T hγ.2, ?_⟩
  obtain ⟨i, hi⟩ := exists_triangleAngle_eq_maxTriangleAngle T
  have hobt : Real.pi / 2 < ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
    rw [← triangleAngle_apply, hi]
    exact hγ.1
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hik : i ≠ i + 2 := by fin_cases i <;> decide
  have hjk : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  exact T.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle hij hik hjk hobt

end Consequences

/-! ### Explicit planar witnesses and refutation of the Corsten–Frankl conjecture -/

section PlanarWitnesses

private noncomputable def planarTriangle (x₁ x₂ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![!₂[0, 0], !₂[x₁, 0], !₂[x₂, y₂]]
  independent := by
    rw [affineIndependent_iff]
    intro s w hw hvec i hi
    let u : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hu_sum : u 0 + u 1 + u 2 = 0 := by
      have : ∑ k : Fin 3, u k = 0 := by simpa [u] using hw
      simpa [Fin.sum_univ_three, add_assoc] using this
    have hu_vec : ∑ k : Fin 3, u k • ![!₂[0, 0], !₂[x₁, 0], !₂[x₂, y₂]] k = 0 := by
      simpa [u] using hvec
    have hu2 : u 2 = 0 := by
      have hcoord := congr_fun (congr_arg WithLp.ofLp hu_vec) 1
      simp [Fin.sum_univ_three] at hcoord
      exact hcoord.resolve_right hy₂
    have hu1 : u 1 = 0 := by
      have hcoord := congr_fun (congr_arg WithLp.ofLp hu_vec) 0
      simp [Fin.sum_univ_three, hu2] at hcoord
      exact hcoord.resolve_right hx₁
    have hu0 : u 0 = 0 := by linarith
    have hui : u i = 0 := by fin_cases i <;> assumption
    simpa [u, hi] using hui

private lemma planarTriangle_dist_sq {x₁ x₂ y₂ : ℝ} (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    let T := planarTriangle x₁ x₂ y₂ hx₁ hy₂
    dist (T.points 0) (T.points 1) ^ 2 = x₁ ^ 2 ∧
      dist (T.points 0) (T.points 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 ∧
      dist (T.points 1) (T.points 2) ^ 2 = (x₂ - x₁) ^ 2 + y₂ ^ 2 := by
  intro T
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_sq_eq]
    norm_num [T, planarTriangle, Fin.sum_univ_two, Real.dist_eq]
  · rw [EuclideanSpace.dist_sq_eq]
    norm_num [T, planarTriangle, Fin.sum_univ_two, Real.dist_eq]
  · rw [EuclideanSpace.dist_sq_eq]
    norm_num [T, planarTriangle, Fin.sum_univ_two, Real.dist_eq]
    ring

private lemma planarTriangle_diam_eq {x₁ x₂ y₂ : ℝ} (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h01 : x₁ ^ 2 ≤ (x₂ - x₁) ^ 2 + y₂ ^ 2)
    (h02 : x₂ ^ 2 + y₂ ^ 2 ≤ (x₂ - x₁) ^ 2 + y₂ ^ 2) :
    let T := planarTriangle x₁ x₂ y₂ hx₁ hy₂
    dist (T.points 1) (T.points 2) = Metric.diam (Set.range T.points) := by
  intro T
  obtain ⟨hd01, hd02, hd12⟩ := planarTriangle_dist_sq hx₁ hy₂
  have h12_nonneg : 0 ≤ dist (T.points 1) (T.points 2) := dist_nonneg
  have hle01 : dist (T.points 0) (T.points 1) ≤ dist (T.points 1) (T.points 2) := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq h12_nonneg, hd01, hd12]
    exact Real.sqrt_le_sqrt h01
  have hle02 : dist (T.points 0) (T.points 2) ≤ dist (T.points 1) (T.points 2) := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq h12_nonneg, hd02, hd12]
    exact Real.sqrt_le_sqrt h02
  refine le_antisymm (dist_points_le_diam T 1 2) ?_
  refine Metric.diam_le_of_forall_dist_le h12_nonneg ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;>
    simp [h12_nonneg, hle01, hle02, dist_comm (T.points 1) (T.points 0),
      dist_comm (T.points 2) (T.points 0), dist_comm (T.points 2) (T.points 1)]

/-- Explicit planar obtuse triangle with vertices `(0, 0)`, `(2, 0)`, `(-1, 2)` whose largest
interior angle lies strictly in `(π / 2, 3 * π / 4)`. -/
noncomputable def obtuseBelow135Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  planarTriangle 2 (-1) 2 (by norm_num) (by norm_num)

/-- The largest interior angle of `obtuseBelow135Triangle` lies in `(π / 2, 3 * π / 4)`. -/
theorem maxTriangleAngle_obtuseBelow135Triangle_mem_Ioo :
    maxTriangleAngle obtuseBelow135Triangle ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
  have hdiam :
      dist (obtuseBelow135Triangle.points 1) (obtuseBelow135Triangle.points 2) =
        Metric.diam (Set.range obtuseBelow135Triangle.points) :=
    planarTriangle_diam_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmax :
      ∠ (obtuseBelow135Triangle.points 1) (obtuseBelow135Triangle.points 0)
          (obtuseBelow135Triangle.points 2) =
        maxTriangleAngle obtuseBelow135Triangle :=
    angle_opposite_diam_eq_maxTriangleAngle obtuseBelow135Triangle
      (by decide) (by decide) (by decide) hdiam
  refine ⟨?_, ?_⟩
  · rw [← hmax]
    refine InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp ?_
    simp [obtuseBelow135Triangle, planarTriangle, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
  · rw [← hmax]
    refine (lem_angle_disk_lt obtuseBelow135Triangle (i₀ := 1) (i₁ := 2) (i₂ := 0)
      (by decide) (by decide) (by decide) hdiam).mpr ?_
    obtain ⟨hd01, hd02, hd12⟩ :=
      planarTriangle_dist_sq (x₁ := (2 : ℝ)) (x₂ := -1) (y₂ := 2) (by norm_num) (by norm_num)
    rw [dist_comm (obtuseBelow135Triangle.points 2) (obtuseBelow135Triangle.points 0),
      dist_comm (obtuseBelow135Triangle.points 1) (obtuseBelow135Triangle.points 0)]
    dsimp [obtuseBelow135Triangle] at hd01 hd02 hd12 ⊢
    rw [hd01, hd02, hd12]
    norm_num

/-- `obtuseBelow135Triangle` is an obtuse triangle. -/
theorem isObtuseTriangle_obtuseBelow135Triangle :
    IsObtuseTriangle obtuseBelow135Triangle :=
  (isObtuse_and_isDiameterRamsey_of_mem_Ioo obtuseBelow135Triangle
    maxTriangleAngle_obtuseBelow135Triangle_mem_Ioo).1

/-- `obtuseBelow135Triangle` is diameter-Ramsey. -/
theorem isDiameterRamsey_obtuseBelow135Triangle :
    EuclideanGeometry.IsDiameterRamsey (Set.range obtuseBelow135Triangle.points) :=
  (isObtuse_and_isDiameterRamsey_of_mem_Ioo obtuseBelow135Triangle
    maxTriangleAngle_obtuseBelow135Triangle_mem_Ioo).2.1

/-- The circumcenter of `obtuseBelow135Triangle` lies strictly outside the convex hull of its
vertices. -/
theorem circumcenter_notMem_convexHull_obtuseBelow135Triangle :
    obtuseBelow135Triangle.circumcenter ∉ convexHull ℝ (Set.range obtuseBelow135Triangle.points) :=
  (isObtuse_and_isDiameterRamsey_of_mem_Ioo obtuseBelow135Triangle
    maxTriangleAngle_obtuseBelow135Triangle_mem_Ioo).2.2

/-- There exists an obtuse Euclidean triangle that is diameter-Ramsey. -/
theorem exists_obtuse_isDiameterRamsey_triangle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsObtuseTriangle T ∧ EuclideanGeometry.IsDiameterRamsey (Set.range T.points) :=
  ⟨obtuseBelow135Triangle, isObtuseTriangle_obtuseBelow135Triangle,
    isDiameterRamsey_obtuseBelow135Triangle⟩

/-- Refutation of the Corsten–Frankl simplex conjecture already for `2`-dimensional simplices. -/
theorem not_corstenFranklSimplexConjecture_dim_two :
    ¬∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (EuclideanGeometry.IsDiameterRamsey (Set.range T.points) ↔
        T.circumcenter ∈ convexHull ℝ (Set.range T.points)) := by
  intro h
  exact circumcenter_notMem_convexHull_obtuseBelow135Triangle
    ((h obtuseBelow135Triangle).mp isDiameterRamsey_obtuseBelow135Triangle)

/-- Disproof of `EuclideanGeometry.CorstenFranklSimplexConjecture`. -/
theorem not_corstenFranklSimplexConjecture :
    ¬EuclideanGeometry.CorstenFranklSimplexConjecture := by
  intro h
  exact not_corstenFranklSimplexConjecture_dim_two
    (fun T ↦ (EuclideanGeometry.corstenFranklSimplexConjecture_iff.mp h) 2 (by decide) T)

/-- Explicit planar triangle with vertices `(0, 0)`, `(2, 0)`, `(-2, 1)` whose largest interior
angle strictly exceeds `3 * π / 4` (`135°`). -/
noncomputable def above135Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  planarTriangle 2 (-2) 1 (by norm_num) (by norm_num)

/-- The largest interior angle of `above135Triangle` strictly exceeds `3 * π / 4`. -/
theorem three_pi_div_four_lt_maxTriangleAngle_above135Triangle :
    3 * Real.pi / 4 < maxTriangleAngle above135Triangle := by
  have hdiam :
      dist (above135Triangle.points 1) (above135Triangle.points 2) =
        Metric.diam (Set.range above135Triangle.points) :=
    planarTriangle_diam_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmax :
      ∠ (above135Triangle.points 1) (above135Triangle.points 0) (above135Triangle.points 2) =
        maxTriangleAngle above135Triangle :=
    angle_opposite_diam_eq_maxTriangleAngle above135Triangle
      (by decide) (by decide) (by decide) hdiam
  rw [← hmax]
  refine (lem_angle_disk_gt above135Triangle (i₀ := 1) (i₁ := 2) (i₂ := 0)
    (by decide) (by decide) (by decide) hdiam).mpr ?_
  obtain ⟨hd01, hd02, hd12⟩ :=
    planarTriangle_dist_sq (x₁ := (2 : ℝ)) (x₂ := -2) (y₂ := 1) (by norm_num) (by norm_num)
  rw [dist_comm (above135Triangle.points 2) (above135Triangle.points 0),
    dist_comm (above135Triangle.points 1) (above135Triangle.points 0)]
  dsimp [above135Triangle] at hd01 hd02 hd12 ⊢
  rw [hd01, hd02, hd12]
  norm_num

/-- `above135Triangle` is not diameter-Ramsey. -/
theorem not_isDiameterRamsey_above135Triangle :
    ¬EuclideanGeometry.IsDiameterRamsey (Set.range above135Triangle.points) :=
  not_isDiameterRamsey_of_three_pi_div_four_lt above135Triangle
    three_pi_div_four_lt_maxTriangleAngle_above135Triangle

/-- Explicit planar endpoint triangle with vertices `(0, 0)`, `(1, 0)`, `(-1, 1)` having largest
interior angle exactly `3 * π / 4` (`135°`). -/
noncomputable def endpoint135Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  planarTriangle 1 (-1) 1 (by norm_num) (by norm_num)

/-- The largest interior angle of `endpoint135Triangle` equals `3 * π / 4` (`135°`). -/
theorem maxTriangleAngle_endpoint135Triangle :
    maxTriangleAngle endpoint135Triangle = 3 * Real.pi / 4 := by
  have hdiam :
      dist (endpoint135Triangle.points 1) (endpoint135Triangle.points 2) =
        Metric.diam (Set.range endpoint135Triangle.points) :=
    planarTriangle_diam_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmax :
      ∠ (endpoint135Triangle.points 1) (endpoint135Triangle.points 0)
          (endpoint135Triangle.points 2) =
        maxTriangleAngle endpoint135Triangle :=
    angle_opposite_diam_eq_maxTriangleAngle endpoint135Triangle
      (by decide) (by decide) (by decide) hdiam
  rw [← hmax]
  refine (lem_angle_disk_eq endpoint135Triangle (i₀ := 1) (i₁ := 2) (i₂ := 0)
    (by decide) (by decide) (by decide) hdiam).mpr ?_
  obtain ⟨hd01, hd02, hd12⟩ :=
    planarTriangle_dist_sq (x₁ := (1 : ℝ)) (x₂ := -1) (y₂ := 1) (by norm_num) (by norm_num)
  rw [dist_comm (endpoint135Triangle.points 2) (endpoint135Triangle.points 0),
    dist_comm (endpoint135Triangle.points 1) (endpoint135Triangle.points 0)]
  dsimp [endpoint135Triangle] at hd01 hd02 hd12 ⊢
  rw [hd01, hd02, hd12]
  norm_num

/-- The circumradius of `endpoint135Triangle` equals `Metric.diam / √2`. -/
theorem circumradius_endpoint135Triangle :
    endpoint135Triangle.circumradius = Metric.diam (Set.range endpoint135Triangle.points) / √2 :=
  (circumradius_eq_diam_div_sqrt_two_iff endpoint135Triangle).mp
    maxTriangleAngle_endpoint135Triangle

end PlanarWitnesses

end Papers.arxiv_2604_22090
