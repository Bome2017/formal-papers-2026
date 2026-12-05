module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Vassilev, "A note on an inequality
   involving the sides and medians in a triangle", arXiv:2602.15054 (v2),
   https://arxiv.org/abs/2602.15054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15054.Defs

import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Nagel Splitters and Vassilev's Open-Problem Counterexample

This module formalizes the perimeter-bisecting Cevians (splitters) passing through the Nagel
point of a Euclidean triangle, together with the identities, monotonicity properties, and
`(4, 16, 18)` counterexample from the Remark in Section 4 of Peter Vassilev, *A note on an
inequality involving the sides and medians in a triangle* (`arXiv:2602.15054v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2602_15054.semiperimeter`: semiperimeter $s = (a_0 + a_1 + a_2)/2$ of a triangle.
* `Papers.arxiv_2602_15054.nagelPoint`: the Nagel point $N$ with barycentric coordinates
  $(s - a_i) / s$, proved to lie in `T.interior`.
* `Papers.arxiv_2602_15054.splitterFoot`: the splitter foot `T.cevianPoint (nagelPoint T) i`,
  proved to bisect the perimeter, lie strictly on the opposite edge, and coincide with Mathlib's
  excircle touchpoint `T.touchpoint {i} i`.
* `Papers.arxiv_2602_15054.splitterLength`: the splitter length $n_i$ from vertex `i` to
  `splitterFoot T i`, with the closed-form formula $n_i^2 = s ((a_k - a_j)^2 / a_i + s - a_i)$.
* `Papers.arxiv_2602_15054.splitterLength_anti_mono` and
  `Papers.arxiv_2602_15054.middle_side_mul_splitter_ge_max`: verification that for
  $a \le b \le c$, the splitters satisfy $n_a \ge n_b \ge n_c$ and
  $b n_b \ge \max(a n_a, c n_c)$.
* `Papers.arxiv_2602_15054.exists_splitter_openProblem_counterexample`: the obtuse `(4, 16, 18)`
  triangle whose splitters satisfy both $n_a \ge n_b \ge n_c$ and $b n_b \ge \max(a n_a, c n_c)$
  (with $c n_c > a n_a$), while both `(1^*)` and `(2^*)` fail.

## Source correspondence

* Remark on splitters in `mediansinequalityv2.tex` (`arXiv:2602.15054v2`, Section 4, lines
  425–469): splitter length formulas (lines 428–433), monotonicity identities and inequalities
  (lines 434–442), middle weighted splitter inequality $B \ge \max(A, C)$ (lines 444–465), and
  the obtuse `(4, 16, 18)` counterexample (lines 467–468).
-/

public section

namespace Papers.arxiv_2602_15054

open EuclideanGeometry Affine PaperLib.Affine.Simplex

section EuclideanTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Semiperimeter -/

/-- Semiperimeter $s = \frac{a_0 + a_1 + a_2}{2}$ of a Euclidean triangle `T`. -/
noncomputable def semiperimeter (T : Affine.Triangle ℝ P) : ℝ :=
  (sideLength T 0 + sideLength T 1 + sideLength T 2) / 2

theorem semiperimeter_def (T : Affine.Triangle ℝ P) :
    semiperimeter T = (sideLength T 0 + sideLength T 1 + sideLength T 2) / 2 := by
  rfl

/-- Expressing `semiperimeter T` as `(sideLength T i + sideLength T j + sideLength T k) / 2` for
any pairwise distinct triple of vertex indices `i, j, k`. -/
theorem semiperimeter_eq_add (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    semiperimeter T = (sideLength T i + sideLength T j + sideLength T k) / 2 := by
  rw [semiperimeter_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

/-- Every Euclidean triangle has strictly positive semiperimeter. -/
theorem semiperimeter_pos (T : Affine.Triangle ℝ P) : 0 < semiperimeter T := by
  rw [semiperimeter_def]
  have h0 := sideLength_pos T 0
  have h1 := sideLength_pos T 1
  have h2 := sideLength_pos T 2
  linarith

/-- Every side length of a Euclidean triangle is strictly less than the semiperimeter. -/
theorem sideLength_lt_semiperimeter (T : Affine.Triangle ℝ P) (i : Fin 3) :
    sideLength T i < semiperimeter T := by
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hlt := sideLength_lt_add T hjk hik.symm hij.symm
  rw [semiperimeter_eq_add T hij hjk hik]
  linarith

@[simp]
theorem semiperimeter_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    semiperimeter (T.reindex e) = semiperimeter T := by
  rw [semiperimeter_def, sideLength_reindex, sideLength_reindex, sideLength_reindex,
    ← semiperimeter_eq_add T (e.symm.injective.ne (by decide))
      (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide))]

/-! ### Nagel point -/

/-- The Nagel point of a Euclidean triangle `T`, given in barycentric coordinates by
$\frac{s - a_i}{s}$ at each vertex `i`. -/
noncomputable def nagelPoint (T : Affine.Triangle ℝ P) : P :=
  Finset.univ.affineCombination ℝ T.points
    (fun i ↦ (semiperimeter T - sideLength T i) / semiperimeter T)

theorem nagelPoint_def (T : Affine.Triangle ℝ P) :
    nagelPoint T = Finset.univ.affineCombination ℝ T.points
      (fun i ↦ (semiperimeter T - sideLength T i) / semiperimeter T) := by
  rfl

/-- The normalized Nagel barycentric weights sum to `1`. -/
theorem sum_nagelWeights_eq_one (T : Affine.Triangle ℝ P) :
    ∑ i : Fin 3, (semiperimeter T - sideLength T i) / semiperimeter T = 1 := by
  have hsum : sideLength T 0 + sideLength T 1 + sideLength T 2 ≠ 0 := by
    linarith [sideLength_pos T 0, sideLength_pos T 1, sideLength_pos T 2]
  rw [Fin.sum_univ_three, semiperimeter_def]
  field_simp [hsum]
  ring

/-- The Nagel point lies in the open interior `T.interior`. -/
theorem nagelPoint_mem_interior (T : Affine.Triangle ℝ P) : nagelPoint T ∈ T.interior := by
  rw [nagelPoint_def, T.affineCombination_mem_interior_iff (sum_nagelWeights_eq_one T)]
  intro i
  have hs := semiperimeter_pos T
  have hlt := sideLength_lt_semiperimeter T i
  have ha := sideLength_pos T i
  exact ⟨div_pos (sub_pos.mpr hlt) hs, (div_lt_one hs).mpr (by linarith)⟩

/-- The `i`-th barycentric coordinate of `nagelPoint T` is `(semiperimeter T - sideLength T i) /
semiperimeter T`. -/
theorem barycentricCoord_nagelPoint (T : Affine.Triangle ℝ P) (i : Fin 3) :
    barycentricCoord T (nagelPoint T) i =
      (semiperimeter T - sideLength T i) / semiperimeter T := by
  have hbary := barycentricCoord_affineCombination T (sum_nagelWeights_eq_one T)
  rw [nagelPoint_def]
  exact congrFun hbary i

@[simp]
theorem nagelPoint_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    nagelPoint (T.reindex e) = nagelPoint T := by
  rw [nagelPoint_def, nagelPoint_def]
  have hw :
      (fun i ↦ (semiperimeter (T.reindex e) - sideLength (T.reindex e) i) /
        semiperimeter (T.reindex e)) =
      (fun i ↦ (semiperimeter T - sideLength T i) / semiperimeter T) ∘ e.symm := by
    ext i
    simp
  have hp : (T.reindex e).points = T.points ∘ e.symm := rfl
  have hmap : Finset.univ.map e.symm.toEmbedding = Finset.univ := by
    ext x
    simp
  have hcomb := Finset.affineCombination_map Finset.univ e.symm.toEmbedding
    (fun i ↦ (semiperimeter T - sideLength T i) / semiperimeter T) T.points
  rw [hmap] at hcomb
  rw [hw, hp]
  exact hcomb.symm

/-! ### Splitter feet, perimeter bisection, and excircle touchpoint -/

/-- Foot of the `i`-th splitter of `T` on the opposite side, defined as the Cevian projection of
`nagelPoint T`. -/
noncomputable def splitterFoot (T : Affine.Triangle ℝ P) (i : Fin 3) : P :=
  cevianPoint T (nagelPoint T) i

theorem splitterFoot_def (T : Affine.Triangle ℝ P) :
    splitterFoot T = fun i ↦ cevianPoint T (nagelPoint T) i := by
  rfl

@[simp]
theorem splitterFoot_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    splitterFoot T i = cevianPoint T (nagelPoint T) i := by
  rfl

/-- The splitter feet form an internal Cevian family on `T`. -/
theorem isInternalCevianFamily_splitterFoot (T : Affine.Triangle ℝ P) :
    IsInternalCevianFamily T (splitterFoot T) :=
  isInternalCevianFamily_cevianPoint T (nagelPoint_mem_interior T)

/-- Line-map representation of `splitterFoot T i` along the opposite side
`[T.points j, T.points k]`. -/
theorem splitterFoot_eq_lineMap (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    splitterFoot T i = AffineMap.lineMap (T.points j) (T.points k)
      ((semiperimeter T - sideLength T k) / sideLength T i) := by
  rw [splitterFoot_apply,
    cevianPoint_eq_lineMap_opposite T (nagelPoint_mem_interior T) hij hjk hik,
    barycentricCoord_nagelPoint, barycentricCoord_nagelPoint]
  have hs := semiperimeter_pos T
  have hai := sideLength_pos T i
  have hsum : 2 * semiperimeter T = sideLength T i + sideLength T j + sideLength T k := by
    rw [semiperimeter_eq_add T hij hjk hik]; ring
  have hden : (semiperimeter T - sideLength T j) / semiperimeter T +
      (semiperimeter T - sideLength T k) / semiperimeter T =
      sideLength T i / semiperimeter T := by
    field_simp [hs.ne']
    linarith
  rw [hden]
  congr 1
  field_simp [hs.ne', hai.ne']

/-- The splitter foot `splitterFoot T i` lies strictly between `T.points j` and `T.points k`. -/
theorem sbtw_splitterFoot (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : Sbtw ℝ (T.points j) (splitterFoot T i) (T.points k) :=
  sbtw_cevianPoint T (nagelPoint_mem_interior T) hij hjk hik

/-- The Nagel point lies strictly between `T.points i` and `splitterFoot T i`. -/
theorem sbtw_point_nagelPoint_splitterFoot (T : Affine.Triangle ℝ P) (i : Fin 3) :
    Sbtw ℝ (T.points i) (nagelPoint T) (splitterFoot T i) := by
  rw [splitterFoot_apply]
  have hline := lineMap_cevianPoint_self T (nagelPoint_mem_interior T) i
  have hb := barycentricCoord_mem_Ioo_of_mem_interior T (nagelPoint_mem_interior T) i
  have hne : cevianPoint T (nagelPoint T) i ≠ T.points i := by
    intro heq
    have hface := cevianPoint_mem_affineSpan_faceOpposite T (nagelPoint_mem_interior T) i
    rw [heq] at hface
    exact T.points_notMem_affineSpan_faceOpposite i hface
  have hsbtw : Sbtw ℝ (cevianPoint T (nagelPoint T) i)
      (AffineMap.lineMap (cevianPoint T (nagelPoint T) i) (T.points i)
        (barycentricCoord T (nagelPoint T) i))
      (T.points i) :=
    sbtw_lineMap_iff.mpr ⟨hne, hb.1, hb.2⟩
  rw [hline] at hsbtw
  exact hsbtw.symm

theorem splitterFoot_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    splitterFoot (T.reindex e) i = splitterFoot T (e.symm i) := by
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hij' : e.symm i ≠ e.symm j := e.symm.injective.ne hij
  have hjk' : e.symm j ≠ e.symm k := e.symm.injective.ne hjk
  have hik' : e.symm i ≠ e.symm k := e.symm.injective.ne hik
  rw [splitterFoot_eq_lineMap (T.reindex e) hij hjk hik,
    splitterFoot_eq_lineMap T hij' hjk' hik']
  simp

/-- Distance from `T.points j` to `splitterFoot T i` equals $s - a_k$. -/
theorem dist_point_splitterFoot_left (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points j) (splitterFoot T i) = semiperimeter T - sideLength T k := by
  rw [splitterFoot_eq_lineMap T hij hjk hik, dist_comm, dist_eq_norm_vsub,
    AffineMap.lineMap_apply, vadd_vsub, norm_smul, ← dist_eq_norm_vsub, dist_comm,
    ← sideLength_eq_dist T hij hjk hik]
  have hs_sub : 0 ≤ (semiperimeter T - sideLength T k) / sideLength T i :=
    div_nonneg (sub_nonneg.mpr (sideLength_lt_semiperimeter T k).le) (sideLength_nonneg T i)
  rw [Real.norm_of_nonneg hs_sub, div_mul_cancel₀ _ (sideLength_ne_zero T i)]

/-- Distance from `T.points k` to `splitterFoot T i` equals $s - a_j$. -/
theorem dist_point_splitterFoot_right (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points k) (splitterFoot T i) = semiperimeter T - sideLength T j := by
  have hadd := Wbtw.dist_add_dist (sbtw_splitterFoot T hij hjk hik).wbtw
  rw [dist_point_splitterFoot_left T hij hjk hik, dist_comm (splitterFoot T i) (T.points k),
    ← sideLength_eq_dist T hij hjk hik] at hadd
  have hsum : 2 * semiperimeter T = sideLength T i + sideLength T j + sideLength T k := by
    rw [semiperimeter_eq_add T hij hjk hik]; ring
  linarith

/-- Each splitter bisects the perimeter of `T` into two polygonal paths of length
`semiperimeter T`. -/
theorem splitterFoot_bisects_perimeter (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    dist (T.points i) (T.points j) + dist (T.points j) (splitterFoot T i) = semiperimeter T ∧
      dist (T.points i) (T.points k) + dist (T.points k) (splitterFoot T i) =
        semiperimeter T := by
  refine ⟨?_, ?_⟩
  · rw [← sideLength_eq_dist T hik.symm hij hjk.symm,
      dist_point_splitterFoot_left T hij hjk hik]
    ring
  · rw [← sideLength_eq_dist T hij.symm hik hjk,
      dist_point_splitterFoot_right T hij hjk hik]
    ring

/-- The splitter foot `splitterFoot T i` coincides with the touchpoint `T.touchpoint {i} i` of the
`{i}`-excircle on the opposite side. -/
theorem splitterFoot_eq_touchpoint (T : Affine.Triangle ℝ P) (i : Fin 3) :
    splitterFoot T i = T.touchpoint {i} i := by
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hex : T.ExcenterExists {i} := T.excenterExists_singleton i
  have hti := hex.isTangentAt_touchpoint i
  have htj := hex.isTangentAt_touchpoint j
  have htk := hex.isTangentAt_touchpoint k
  have hmem_ij : T.points i ∈ affineSpan ℝ (Set.range (T.faceOpposite j).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hij
  have hmem_ik : T.points i ∈ affineSpan ℝ (Set.range (T.faceOpposite k).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hik
  have hmem_ji : T.points j ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hij.symm
  have hmem_jk : T.points j ∈ affineSpan ℝ (Set.range (T.faceOpposite k).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hjk
  have hmem_ki : T.points k ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hik.symm
  have hmem_kj : T.points k ∈ affineSpan ℝ (Set.range (T.faceOpposite j).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr hjk.symm
  have hdi : dist (T.points i) (T.touchpoint {i} j) = dist (T.points i) (T.touchpoint {i} k) :=
    htj.dist_eq_of_mem_of_mem htk hmem_ij hmem_ik
  have hdj : dist (T.points j) (T.touchpoint {i} i) = dist (T.points j) (T.touchpoint {i} k) :=
    hti.dist_eq_of_mem_of_mem htk hmem_ji hmem_jk
  have hdk : dist (T.points k) (T.touchpoint {i} i) = dist (T.points k) (T.touchpoint {i} j) :=
    hti.dist_eq_of_mem_of_mem htj hmem_ki hmem_kj
  have hs_i := Wbtw.dist_add_dist (T.sbtw_touchpoint_singleton hij.symm hjk hik).wbtw
  have hs_j := Wbtw.dist_add_dist (T.touchpoint_singleton_sbtw hij hik hjk).wbtw
  have hs_k := Wbtw.dist_add_dist (T.touchpoint_singleton_sbtw hik hij hjk.symm).wbtw
  rw [← sideLength_eq_dist T hij hjk hik,
    dist_comm (T.touchpoint {i} i) (T.points k)] at hs_i
  rw [dist_comm (T.touchpoint {i} j) (T.points k),
    dist_comm (T.points k) (T.points i), ← sideLength_eq_dist T hij.symm hik hjk,
    dist_comm (T.touchpoint {i} j) (T.points i)] at hs_j
  rw [dist_comm (T.touchpoint {i} k) (T.points j),
    dist_comm (T.points j) (T.points i), ← sideLength_eq_dist T hik.symm hij hjk.symm,
    dist_comm (T.touchpoint {i} k) (T.points i)] at hs_k
  have hsum : 2 * semiperimeter T = sideLength T i + sideLength T j + sideLength T k := by
    rw [semiperimeter_eq_add T hij hjk hik]; ring
  have hleft : dist (T.points j) (T.touchpoint {i} i) = semiperimeter T - sideLength T k := by
    linarith
  have hright : dist (T.touchpoint {i} i) (T.points k) = semiperimeter T - sideLength T j := by
    rw [dist_comm]
    linarith
  have hline : T.touchpoint {i} i = AffineMap.lineMap (T.points j) (T.points k)
      ((semiperimeter T - sideLength T k) / sideLength T i) := by
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [← sideLength_eq_dist T hij hjk hik, hleft,
        div_mul_cancel₀ _ (sideLength_ne_zero T i)]
    · rw [← sideLength_eq_dist T hij hjk hik, hright]
      field_simp [sideLength_ne_zero T i]
      linarith
  rw [splitterFoot_eq_lineMap T hij hjk hik, hline]

/-! ### Splitter lengths and closed-form formula -/

/-- Length $n_i$ of the splitter of a Euclidean triangle `T` from vertex `i` to
`splitterFoot T i`. -/
noncomputable def splitterLength (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  dist (T.points i) (splitterFoot T i)

theorem splitterLength_def (T : Affine.Triangle ℝ P) :
    splitterLength T = fun i ↦ dist (T.points i) (splitterFoot T i) := by
  rfl

@[simp]
theorem splitterLength_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    splitterLength T i = dist (T.points i) (cevianPoint T (nagelPoint T) i) := by
  rfl

/-- Every splitter of a non-degenerate triangle has strictly positive length. -/
theorem splitterLength_pos (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 < splitterLength T i := by
  rw [splitterLength_apply, ← splitterFoot_apply, dist_pos]
  exact (sbtw_point_nagelPoint_splitterFoot T i).left_ne_right

theorem splitterLength_nonneg (T : Affine.Triangle ℝ P) (i : Fin 3) : 0 ≤ splitterLength T i :=
  (splitterLength_pos T i).le

theorem splitterLength_ne_zero (T : Affine.Triangle ℝ P) (i : Fin 3) : splitterLength T i ≠ 0 :=
  (splitterLength_pos T i).ne'

theorem splitterLength_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    splitterLength (T.reindex e) i = splitterLength T (e.symm i) := by
  have hfoot := splitterFoot_reindex T e i
  rw [splitterLength_apply, ← splitterFoot_apply, hfoot]
  rfl

/-- Squared-length formula for the `i`-th splitter of `T`:
$n_i^2 = s\left(\frac{(a_k - a_j)^2}{a_i} + s - a_i\right)$. -/
theorem splitterLength_sq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    splitterLength T i ^ 2 =
      semiperimeter T *
        ((sideLength T k - sideLength T j) ^ 2 / sideLength T i +
          semiperimeter T - sideLength T i) := by
  rw [splitterLength_apply, ← splitterFoot_apply, splitterFoot_eq_lineMap T hij hjk hik]
  have hai := sideLength_pos T i
  have hs_k := sideLength_lt_semiperimeter T k
  have hs_j := sideLength_lt_semiperimeter T j
  have hsum : 2 * semiperimeter T = sideLength T i + sideLength T j + sideLength T k := by
    rw [semiperimeter_eq_add T hij hjk hik]; ring
  have ht0 : 0 ≤ (semiperimeter T - sideLength T k) / sideLength T i :=
    div_nonneg (sub_nonneg.mpr hs_k.le) hai.le
  have ht1 : (semiperimeter T - sideLength T k) / sideLength T i ≤ 1 := by
    rw [div_le_one hai]
    linarith
  rw [dist_point_lineMap_opposite_sq T hij hjk hik ht0 ht1, semiperimeter_eq_add T hij hjk hik]
  field_simp [hai.ne']
  ring

/-- Square-root formula for the `i`-th splitter length (`mediansinequalityv2.tex`, lines
429–431): $n_i = \sqrt{s}\sqrt{\frac{(a_k - a_j)^2}{a_i} + s - a_i}$. -/
theorem splitterLength_eq_sqrt (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    splitterLength T i =
      Real.sqrt (semiperimeter T) *
        Real.sqrt ((sideLength T k - sideLength T j) ^ 2 / sideLength T i +
          semiperimeter T - sideLength T i) := by
  have hn := splitterLength_nonneg T i
  have hs := semiperimeter_pos T
  have hsq := splitterLength_sq T hij hjk hik
  calc
    splitterLength T i = Real.sqrt (splitterLength T i ^ 2) := (Real.sqrt_sq hn).symm
    _ = Real.sqrt (semiperimeter T *
          ((sideLength T k - sideLength T j) ^ 2 / sideLength T i +
            semiperimeter T - sideLength T i)) := by rw [hsq]
    _ = Real.sqrt (semiperimeter T) *
          Real.sqrt ((sideLength T k - sideLength T j) ^ 2 / sideLength T i +
            semiperimeter T - sideLength T i) := Real.sqrt_mul hs.le _

/-! ### Monotonicity and weighted-middle inequalities (`mediansinequalityv2.tex`, lines 434–465) -/

/-- Exact factorization for $a b (n_a^2 - n_b^2) / s = (b - a)(a + b - c)^2$
(`mediansinequalityv2.tex`, line 436). -/
theorem splitterLength_sq_sub_eq_01 (T : Affine.Triangle ℝ P) :
    sideLength T 0 * sideLength T 1 * (splitterLength T 0 ^ 2 - splitterLength T 1 ^ 2) /
        semiperimeter T =
      (sideLength T 1 - sideLength T 0) *
        (sideLength T 0 + sideLength T 1 - sideLength T 2) ^ 2 := by
  rw [splitterLength_sq T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    splitterLength_sq T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)]
  have hsum : sideLength T 0 + sideLength T 1 + sideLength T 2 ≠ 0 := by
    linarith [sideLength_pos T 0, sideLength_pos T 1, sideLength_pos T 2]
  have h0 := sideLength_ne_zero T 0
  have h1 := sideLength_ne_zero T 1
  rw [semiperimeter_def]
  field_simp [hsum, h0, h1]
  ring

/-- Exact factorization for $b c (n_b^2 - n_c^2) / s = (c - b)(c + b - a)^2$
(`mediansinequalityv2.tex`, line 440). -/
theorem splitterLength_sq_sub_eq_12 (T : Affine.Triangle ℝ P) :
    sideLength T 1 * sideLength T 2 * (splitterLength T 1 ^ 2 - splitterLength T 2 ^ 2) /
        semiperimeter T =
      (sideLength T 2 - sideLength T 1) *
        (sideLength T 2 + sideLength T 1 - sideLength T 0) ^ 2 := by
  rw [splitterLength_sq T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    splitterLength_sq T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)]
  have hsum : sideLength T 0 + sideLength T 1 + sideLength T 2 ≠ 0 := by
    linarith [sideLength_pos T 0, sideLength_pos T 1, sideLength_pos T 2]
  have h1 := sideLength_ne_zero T 1
  have h2 := sideLength_ne_zero T 2
  rw [semiperimeter_def]
  field_simp [hsum, h1, h2]
  ring

/-- For sides $a \le b \le c$, the splitter lengths satisfy $n_a \ge n_b \ge n_c$
(`\eqref{eqcacabcc}`, `mediansinequalityv2.tex`, lines 434–442). -/
theorem splitterLength_anti_mono (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    splitterLength T 2 ≤ splitterLength T 1 ∧ splitterLength T 1 ≤ splitterLength T 0 := by
  have hs := semiperimeter_pos T
  have ha0 := sideLength_pos T 0
  have ha1 := sideLength_pos T 1
  have ha2 := sideLength_pos T 2
  have hn0 := splitterLength_nonneg T 0
  have hn1 := splitterLength_nonneg T 1
  have hn2 := splitterLength_nonneg T 2
  have hdiff01 : 0 ≤ sideLength T 0 * sideLength T 1 *
      (splitterLength T 0 ^ 2 - splitterLength T 1 ^ 2) / semiperimeter T := by
    rw [splitterLength_sq_sub_eq_01]
    exact mul_nonneg (sub_nonneg.mpr h01) (sq_nonneg _)
  have h01' := mul_nonneg hdiff01 hs.le
  rw [div_mul_cancel₀ _ hs.ne'] at h01'
  have hsq01 : splitterLength T 1 ^ 2 ≤ splitterLength T 0 ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right h01' (mul_pos ha0 ha1)]
  have hdiff12 : 0 ≤ sideLength T 1 * sideLength T 2 *
      (splitterLength T 1 ^ 2 - splitterLength T 2 ^ 2) / semiperimeter T := by
    rw [splitterLength_sq_sub_eq_12]
    exact mul_nonneg (sub_nonneg.mpr h12) (sq_nonneg _)
  have h12' := mul_nonneg hdiff12 hs.le
  rw [div_mul_cancel₀ _ hs.ne'] at h12'
  have hsq12 : splitterLength T 2 ^ 2 ≤ splitterLength T 1 ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right h12' (mul_pos ha1 ha2)]
  exact ⟨(sq_le_sq₀ hn2 hn1).mp hsq12, (sq_le_sq₀ hn1 hn0).mp hsq01⟩

/-- Exact identity $(b n_b)^2 - (a n_a)^2 = (2c - a - b)(b - a) s^2$
(`mediansinequalityv2.tex`, lines 448–453). -/
theorem side_mul_splitter_sq_sub_01 (T : Affine.Triangle ℝ P) :
    (sideLength T 1 * splitterLength T 1) ^ 2 - (sideLength T 0 * splitterLength T 0) ^ 2 =
      (2 * sideLength T 2 - sideLength T 0 - sideLength T 1) *
        (sideLength T 1 - sideLength T 0) * semiperimeter T ^ 2 := by
  rw [mul_pow, mul_pow,
    splitterLength_sq T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    splitterLength_sq T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  have h0 := sideLength_ne_zero T 0
  have h1 := sideLength_ne_zero T 1
  rw [semiperimeter_def]
  field_simp [h0, h1]
  ring

/-- Exact identity $(b n_b)^2 - (c n_c)^2 = (c + b - 2a)(c - b) s^2$
(`mediansinequalityv2.tex`, lines 457–461). -/
theorem side_mul_splitter_sq_sub_12 (T : Affine.Triangle ℝ P) :
    (sideLength T 1 * splitterLength T 1) ^ 2 - (sideLength T 2 * splitterLength T 2) ^ 2 =
      (sideLength T 2 + sideLength T 1 - 2 * sideLength T 0) *
        (sideLength T 2 - sideLength T 1) * semiperimeter T ^ 2 := by
  rw [mul_pow, mul_pow,
    splitterLength_sq T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    splitterLength_sq T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)]
  have h1 := sideLength_ne_zero T 1
  have h2 := sideLength_ne_zero T 2
  rw [semiperimeter_def]
  field_simp [h1, h2]
  ring

/-- For sides $a \le b \le c$, the weighted splitter lengths satisfy
$b n_b \ge \max(a n_a, c n_c)$ (`\eqref{BmaxAC}`, `mediansinequalityv2.tex`, lines 444–465). -/
theorem middle_side_mul_splitter_ge_max (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    max (sideLength T 0 * splitterLength T 0) (sideLength T 2 * splitterLength T 2) ≤
      sideLength T 1 * splitterLength T 1 := by
  have ha := mul_nonneg (sideLength_nonneg T 0) (splitterLength_nonneg T 0)
  have hb := mul_nonneg (sideLength_nonneg T 1) (splitterLength_nonneg T 1)
  have hc := mul_nonneg (sideLength_nonneg T 2) (splitterLength_nonneg T 2)
  have hBA_sq : (sideLength T 0 * splitterLength T 0) ^ 2 ≤
      (sideLength T 1 * splitterLength T 1) ^ 2 := by
    have hdiff : 0 ≤ (sideLength T 1 * splitterLength T 1) ^ 2 -
        (sideLength T 0 * splitterLength T 0) ^ 2 := by
      rw [side_mul_splitter_sq_sub_01]
      exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h01)) (sq_nonneg _)
    linarith
  have hBC_sq : (sideLength T 2 * splitterLength T 2) ^ 2 ≤
      (sideLength T 1 * splitterLength T 1) ^ 2 := by
    have hdiff : 0 ≤ (sideLength T 1 * splitterLength T 1) ^ 2 -
        (sideLength T 2 * splitterLength T 2) ^ 2 := by
      rw [side_mul_splitter_sq_sub_12]
      exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h12)) (sq_nonneg _)
    linarith
  exact max_le ((sq_le_sq₀ ha hb).mp hBA_sq) ((sq_le_sq₀ hc hb).mp hBC_sq)

end EuclideanTorsor

/-! ### The `(4, 16, 18)` counterexample (`mediansinequalityv2.tex`, lines 467–468) -/

/-- Vassilev's counterexample (`mediansinequalityv2.tex`, lines 467–468): the obtuse triangle with
sides `(4, 16, 18)` yields internal splitters satisfying both $n_a \ge n_b \ge n_c$ and
$b n_b \ge \max(a n_a, c n_c)$ (indeed $c n_c > a n_a$), while both `(1^*)` and `(2^*)` fail. -/
theorem exists_splitter_openProblem_counterexample :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      sideLength T 0 = 4 ∧ sideLength T 1 = 16 ∧ sideLength T 2 = 18 ∧
      IsInternalCevianFamily T (splitterFoot T) ∧
      splitterLength T 0 = 4 * Real.sqrt 19 ∧
      splitterLength T 1 = (1 / 2) * Real.sqrt 61 * Real.sqrt 19 ∧
      splitterLength T 2 = 3 * Real.sqrt 19 ∧
      splitterLength T 2 ≤ splitterLength T 1 ∧ splitterLength T 1 ≤ splitterLength T 0 ∧
      max (sideLength T 0 * splitterLength T 0) (sideLength T 2 * splitterLength T 2) ≤
        sideLength T 1 * splitterLength T 1 ∧
      sideLength T 0 * splitterLength T 0 < sideLength T 2 * splitterLength T 2 ∧
      (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * splitterLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * splitterLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * splitterLength T 2 < 0 ∧
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * splitterLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * splitterLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * splitterLength T 2 < 0 := by
  obtain ⟨T, ha, hb, hc⟩ :=
    exists_triangle_of_side_lengths (a := 4) (b := 16) (c := 18)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hs : semiperimeter T = 19 := by
    rw [semiperimeter_def, ha, hb, hc]; norm_num
  have hn0 : splitterLength T 0 = 4 * Real.sqrt 19 := by
    rw [splitterLength_eq_sqrt T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      ha, hb, hc, hs]
    have hnum : ((18 : ℝ) - 16) ^ 2 / 4 + 19 - 4 = 4 ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num), mul_comm]
  have hn1 : splitterLength T 1 = (1 / 2) * Real.sqrt 61 * Real.sqrt 19 := by
    rw [splitterLength_eq_sqrt T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
      ha, hb, hc, hs]
    have hnum : ((18 : ℝ) - 4) ^ 2 / 16 + 19 - 16 = 61 / 4 := by norm_num
    rw [hnum, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have hn2 : splitterLength T 2 = 3 * Real.sqrt 19 := by
    rw [splitterLength_eq_sqrt T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
      ha, hb, hc, hs]
    have hnum : ((16 : ℝ) - 4) ^ 2 / 18 + 19 - 18 = 3 ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num), mul_comm]
  have hmono := splitterLength_anti_mono T (by linarith) (by linarith)
  have hmax := middle_side_mul_splitter_ge_max T (by linarith) (by linarith)
  have h19 : 0 < Real.sqrt 19 := by positivity
  have hCA : sideLength T 0 * splitterLength T 0 < sideLength T 2 * splitterLength T 2 := by
    rw [ha, hc, hn0, hn2]
    nlinarith [h19]
  have hsqrt61_gt_half : (15 / 2 : ℝ) < Real.sqrt 61 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbc : Real.sqrt (16 * 18 : ℝ) = 12 * Real.sqrt 2 := by
    rw [show (16 * 18 : ℝ) = 12 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hac : Real.sqrt (4 * 18 : ℝ) = 6 * Real.sqrt 2 := by
    rw [show (4 * 18 : ℝ) = 6 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hab : Real.sqrt (4 * 16 : ℝ) = 8 := by
    rw [show (4 * 16 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfail1 :
      (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * splitterLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * splitterLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * splitterLength T 2 <
        0 := by
    rw [ha, hb, hc, hn0, hn1, hn2, hbc, hac, hab]
    have hcoeff :
        (12 * Real.sqrt 2 - 4) * 4 + (6 * Real.sqrt 2 - 16) * ((1 / 2) * Real.sqrt 61) +
          (8 - 18) * 3 < 0 := by
      have hprod : (15 / 4 : ℝ) * (15 / 2) < (8 - 3 * Real.sqrt 2) * Real.sqrt 61 := by
        nlinarith [hsqrt2_lt, hsqrt61_gt_half]
      linarith
    nlinarith [h19]
  have hfail2 :
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * splitterLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * splitterLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * splitterLength T 2 < 0 := by
    rw [ha, hb, hc, hn0, hn1, hn2]
    have hcoeff :
        ((16 * 18 - 4 ^ 2 : ℝ) * 4 + (4 * 18 - 16 ^ 2) * ((1 / 2) * Real.sqrt 61) +
          (4 * 16 - 18 ^ 2) * 3) < 0 := by
      linarith [hsqrt61_gt_half]
    nlinarith [h19]
  exact ⟨T, ha, hb, hc, isInternalCevianFamily_splitterFoot T, hn0, hn1, hn2, hmono.1, hmono.2,
    hmax, hCA, hfail1, hfail2⟩

end Papers.arxiv_2602_15054
