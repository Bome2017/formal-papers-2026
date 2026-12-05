module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.BaranyFurediCylinder
public import Papers.arxiv_2606_25854.EdgewiseSubdivision
public import Papers.arxiv_2606_25854.SphericalDelaunay
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Global Spherical Contraction and Iterated Delaunay Refinement (`arXiv:2606.25854v1`)

Section 2.2 & Remarks 1–2 (`coveringAlpha_pos`, `coveringAlpha_lt_one`, `contractionFactor_pos`,
`contractionFactor_lt_two`, `coveringAlpha_le_contractionFactor`,
`contractionFactor_tendsto_coveringAlpha`, `contraction_barycentric_eq_half`,
`barycentric_lt_classical_barycentric`, `contraction_centroid_two_eq`,
`contraction_centroid_two_lt_minicenter`, `contraction_centroid_three_gt_minicenter`,
`contraction_edgewise_two`, `edgewise_two_lt_red_refinement`, `edgewise_two_lt_barycentric`,
`edgewise_lt_classical_edgewise`), Theorem 2 (`sphericalCoveringRadius_delaunayRefine_le`),
Corollary 1 (`subset_iteratedDelaunayRefine`, `sphericalCoveringRadius_iteratedDelaunayRefine_le`,
`tendsto_coveringRadius_iteratedDelaunayRefine_zero`,
`tendsto_maxCircumradius_iteratedDelaunayRefine_zero`,
`tendsto_maxDiameter_iteratedDelaunayRefine_zero`), and the $S^2$ octahedron witness
(`octahedronVertices`, `octahedronVertices_card`, `octahedronVertices_coveringRadius_le`,
`octahedronVertices_coveringRadius_eq`, `octahedronVertices_coveringRadius_lt_pi_div_three`,
`contractionFactor_barycentric_octahedronVertices`, `contractionFactor_edgewise_octahedronVertices`,
`octahedronVertices_contraction_witness`). Source discrepancies: none. -/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace

/-! ### Covering Constant Bounds, Contraction Factor, and Scheme Comparisons -/

/-- For every valid refinement scheme and every $d \ge 2$, `0 < coveringAlpha scheme d`. -/
theorem coveringAlpha_pos {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) : 0 < coveringAlpha scheme d := by
  cases scheme with
  | minicenter => rw [coveringAlpha_minicenter]; positivity
  | centroid =>
    rw [coveringAlpha_centroid, centroidAlpha_def]; split_ifs
    · norm_num
    · have : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      exact div_pos (by nlinarith) (by positivity)
  | barycentric => rw [coveringAlpha_barycentric]; norm_num
  | edgewise k =>
    have hk := RefinementScheme.valid_edgewise_iff.mp hvalid
    rw [coveringAlpha_edgewise, caratheodoryBound_def]; dsimp only
    have := Nat.min_le_right k ((d + 1) / 2)
    refine Real.sqrt_pos.mpr (div_pos (mul_pos (Nat.cast_pos.mpr (lt_min (by omega) (by omega)))
      (Nat.cast_pos.mpr (by omega))) (by positivity))

/-- For every valid refinement scheme and every $d \ge 2$, `coveringAlpha scheme d < 1`. -/
theorem coveringAlpha_lt_one {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) : coveringAlpha scheme d < 1 := by
  cases scheme with
  | minicenter =>
    rw [coveringAlpha_minicenter, div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  | centroid =>
    rw [coveringAlpha_centroid, centroidAlpha_def]; split_ifs
    · norm_num
    · rw [div_lt_one (by positivity)]; linarith
  | barycentric => rw [coveringAlpha_barycentric]; norm_num
  | edgewise k =>
    have hk := RefinementScheme.valid_edgewise_iff.mp hvalid; rw [coveringAlpha_edgewise]
    exact (caratheodoryBound_lt_inv_sqrt (by omega : 1 ≤ d) hk).trans
      ((div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))).mpr
        (Real.lt_sqrt_of_sq_lt (by exact_mod_cast (by omega : 1 ^ 2 < k))))

private lemma cos_covRad_pos {d : ℕ} {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X < Real.pi / 2) : 0 < Real.cos (sphericalCoveringRadius X) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [sphericalCoveringRadius_nonneg X, Real.pi_pos], hcov⟩

/-- Positivity of `contractionFactor scheme X` whenever $\mathrm{cov\,rad}(X) < \pi / 2$. -/
theorem contractionFactor_pos {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X < Real.pi / 2) : 0 < contractionFactor scheme X :=
  contractionFactor_def scheme X ▸ div_pos (coveringAlpha_pos hvalid hd) (cos_covRad_pos hcov)

/-- Whenever $\mathrm{cov\,rad}(X) \le \pi / 3$, `contractionFactor scheme X < 2`. -/
theorem contractionFactor_lt_two {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X ≤ Real.pi / 3) : contractionFactor scheme X < 2 := by
  have hcos : 1 / 2 ≤ Real.cos (sphericalCoveringRadius X) := Real.cos_pi_div_three ▸
    Real.strictAntiOn_cos.antitoneOn ⟨sphericalCoveringRadius_nonneg X, hcov.trans (by
      linarith [Real.pi_pos])⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcov
  rw [contractionFactor_def, div_lt_iff₀ (by linarith)]; linarith [coveringAlpha_lt_one hvalid hd]

/-- Lower bound $\alpha \le \tilde{\alpha}$ when $\mathrm{cov\,rad}(X) < \pi / 2$. -/
theorem coveringAlpha_le_contractionFactor {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X < Real.pi / 2) :
    coveringAlpha scheme d ≤ contractionFactor scheme X := by
  rw [contractionFactor_def, le_div_iff₀ (cos_covRad_pos hcov)]
  exact mul_le_of_le_one_right (coveringAlpha_pos hvalid hd).le (Real.cos_le_one _)

/-- Remark 1: $\alpha / \cos(r) \to \alpha$ as $r \to 0$. -/
theorem contractionFactor_tendsto_coveringAlpha (scheme : RefinementScheme) (d : ℕ) :
    Filter.Tendsto (fun r : ℝ ↦ coveringAlpha scheme d / Real.cos r)
      (𝓝 0) (𝓝 (coveringAlpha scheme d)) := by
  simpa only [Pi.div_def, Real.cos_zero, div_one] using (tendsto_const_nhds
    (x := coveringAlpha scheme d)).div (Real.continuous_cos.tendsto 0) (by simp)

/-- Explicit contraction factor for barycentric Delaunay refinement. -/
theorem contraction_barycentric_eq_half {d : ℕ} (X : Finset (SpherePt d)) :
    contractionFactor .barycentric X = (1 / 2) / Real.cos (sphericalCoveringRadius X) := by
  rw [contractionFactor_def, coveringAlpha_barycentric]

/-- Remark 2: Delaunay barycentric constant $1/2 < d/(d+1)$ for all $d \ge 2$. -/
theorem barycentric_lt_classical_barycentric {d : ℕ} (hd : 2 ≤ d) :
    coveringAlpha .barycentric d = 1 / 2 ∧
      coveringAlpha .barycentric d < (d : ℝ) / ((d : ℝ) + 1) := by
  rw [coveringAlpha_barycentric]; refine ⟨rfl, ?_⟩
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith

/-- Remark 2: in $d = 2$, centroid refinement attains $2/3 = d/(d+1)$. -/
theorem contraction_centroid_two_eq (X : Finset (SpherePt 2)) :
    coveringAlpha .centroid 2 = 2 / 3 ∧ coveringAlpha .centroid 2 = (2 : ℝ) / ((2 : ℝ) + 1) ∧
      contractionFactor .centroid X = (2 / 3) / Real.cos (sphericalCoveringRadius X) := by
  rw [contractionFactor_def, coveringAlpha_centroid, centroidAlpha_two]
  exact ⟨rfl, by norm_num, rfl⟩

/-- In $d = 2$, centroid refinement beats minicenter refinement ($2/3 < 1/\sqrt{2}$). -/
theorem contraction_centroid_two_lt_minicenter :
    coveringAlpha .centroid 2 < coveringAlpha .minicenter 2 := by
  rw [coveringAlpha_centroid, centroidAlpha_two, coveringAlpha_minicenter]
  have hsq : ((2 : ℝ) / 3) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 2)]

/-- In $d = 3$, minicenter refinement beats centroid refinement ($1/\sqrt{2} < 4/5$). -/
theorem contraction_centroid_three_gt_minicenter {X : Finset (SpherePt 3)}
    (hcov : sphericalCoveringRadius X < Real.pi / 2) :
    coveringAlpha .minicenter 3 < coveringAlpha .centroid 3 ∧
      contractionFactor .minicenter X < contractionFactor .centroid X := by
  have hlt : coveringAlpha .minicenter 3 < coveringAlpha .centroid 3 := by
    rw [coveringAlpha_minicenter, coveringAlpha_centroid, centroidAlpha_of_three_le le_rfl]
    have hsq : (1 / Real.sqrt 2) ^ 2 < ((((3 : ℕ) : ℝ) ^ 2 - 1) / (((3 : ℕ) : ℝ) ^ 2 + 1)) ^ 2 :=
      by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 2)]
  rw [contractionFactor_def, contractionFactor_def]
  exact ⟨hlt, div_lt_div_of_pos_right hlt (cos_covRad_pos hcov)⟩

/-- Explicit covering constant $\sqrt{(d - 1) / (2 d)}$ for $2$-edgewise refinement ($d \ge 2$). -/
theorem contraction_edgewise_two {d : ℕ} (hd : 2 ≤ d) :
    coveringAlpha (.edgewise 2) d = Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) := by
  rw [coveringAlpha_edgewise, caratheodoryBound_def]; dsimp only; congr 1
  rcases eq_or_lt_of_le hd with rfl | hd3
  · norm_num
  · rw [Nat.min_eq_left (by omega : 2 ≤ (d + 1) / 2), Nat.cast_sub (by omega : 2 ≤ d + 1)]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    push_cast; field_simp; ring

/-- Remark 2: $2$-edgewise Delaunay refinement strictly improves on $1/\sqrt{2}$ for $d \ge 2$. -/
theorem edgewise_two_lt_red_refinement {d : ℕ} (hd : 2 ≤ d) :
    coveringAlpha (.edgewise 2) d < 1 / Real.sqrt 2 := by
  rw [coveringAlpha_edgewise]; simpa using caratheodoryBound_lt_inv_sqrt (by omega : 1 ≤ d) le_rfl

/-- Remark 2: $2$-edgewise Delaunay refinement strictly improves on $d/(d+1)$ for $d \ge 2$. -/
theorem edgewise_two_lt_barycentric {d : ℕ} (hd : 2 ≤ d) :
    coveringAlpha (.edgewise 2) d < (d : ℝ) / ((d : ℝ) + 1) := by
  rw [contraction_edgewise_two hd]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine (Real.sqrt_lt' (by positivity)).mpr ?_
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Remark 2: for $d \ge 3, k \ge 2$, Delaunay $k$-edgewise refinement strictly improves on the
classical $k$-edgewise bound $\min\{1, \lfloor(d + 1)/2\rfloor / k\}$. -/
theorem edgewise_lt_classical_edgewise {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) :
    coveringAlpha (.edgewise k) d < min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) ∧
      coveringAlpha (.edgewise k) d * Metric.diam (Set.range (alternatingVertices (by omega :
        1 ≤ d))) < edgewiseSubdivisionMaxDiam k (alternatingVertices (by omega : 1 ≤ d)) := by
  have hlt : coveringAlpha (.edgewise k) d < min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    by_cases hle : k ≤ (d + 1) / 2
    · rw [min_eq_left ((one_le_div hk_pos).mpr (by exact_mod_cast hle))]
      exact coveringAlpha_lt_one (RefinementScheme.valid_edgewise_iff.mpr hk) (by omega)
    · have hgt : (d + 1) / 2 < k := Nat.lt_of_not_le hle; let m : ℕ := (d + 1) / 2
      rw [show min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) = (m : ℝ) / (k : ℝ) from
        min_eq_right ((div_le_one hk_pos).mpr (by exact_mod_cast hgt.le)),
        coveringAlpha_edgewise, caratheodoryBound_def]; dsimp only; rw [Nat.min_eq_right hgt.le]
      have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have hm_d : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      rw [Nat.cast_sub (by omega), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast; have hcore : (d : ℝ) + 1 - m < m * d := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hcore (mul_pos (by linarith) (sq_pos_of_pos hk_pos))]
  rw [edgewiseSubdivisionMaxDiam_alternatingVertices (by omega : 1 ≤ d) hk,
    diam_range_alternatingVertices (by omega : 1 ≤ d), mul_one, mul_one]; exact ⟨hlt, hlt⟩

/-! ### Auxiliary Convex-Hull, Circumcenter, and Steiner Lifting Lemmas -/

private lemma tupleMinicenter_mem_convexHull {d m : ℕ} (v : Fin (m + 1) → EucSpace d) :
    tupleMinicenter v ∈ convexHull ℝ (Set.range v) := by
  let K := convexHull ℝ (Set.range v); have hK_ne : K.Nonempty := (Set.range_nonempty v).convexHull
  have hK_comp : IsComplete K := ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isComplete
  have hK_conv : Metric.IsGeodesicallyConvex K := Metric.isGeodesicallyConvex_iff.mpr fun
      _ _ _ hγ hx hy _ ht ↦ by
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
    exact (convex_convexHull ℝ _) hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 _)
  have hne := Set.range_nonempty v; have hbdd := (Set.finite_range v).isCompact.isBounded
  let c := Metric.circumcenter hne hbdd; let p := Metric.catZeroProj hK_ne hK_comp hK_conv c
  have hrad_p : Metric.circumradius (Set.range v) p ≤ Metric.circumradius (Set.range v) c := by
    refine Metric.circumradius_le hne ?_; rintro _ ⟨i, rfl⟩
    have := Metric.dist_catZeroProj_sq_add_dist_sq_le hK_ne hK_comp hK_conv c
      (subset_convexHull ℝ _ (Set.mem_range_self i))
    have := Metric.dist_le_circumradius hbdd (Set.mem_range_self i) c
    nlinarith [sq_nonneg (dist c p), dist_nonneg (x := p) (y := v i),
      dist_nonneg (x := c) (y := v i), Metric.circumradius_nonneg (Set.range v) c]
  have := Metric.circumradius_circumcenter_sq_add_dist_sq_le hne hbdd p
  have := Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hne hbdd) p
  have hcp0 : dist p c = 0 := by
    nlinarith [Metric.circumradius_nonneg (Set.range v) p,
      Metric.circumradius_nonneg (Set.range v) c, dist_nonneg (x := p) (y := c)]
  rw [tupleMinicenter_def]; change c ∈ K; rw [← dist_eq_zero.mp hcp0]
  exact Metric.catZeroProj_mem hK_ne hK_comp hK_conv c

private lemma c_add_coe_symm_tupleMinicenter_eq {d : ℕ}
    (W : Submodule ℝ (EucSpace (d + 1))) (e : W ≃ₗᵢ[ℝ] EucSpace d) (c : EucSpace (d + 1))
    {σ : Finset (SpherePt d)} (eqv : Fin (d + 1) ≃ σ)
    (hv_W : ∀ i : Fin (d + 1), ((eqv i).1 : EucSpace (d + 1)) - c ∈ W)
    (hne : (Subtype.val '' (σ : Set (SpherePt d))).Nonempty)
    (hbdd : Bornology.IsBounded (Subtype.val '' (σ : Set (SpherePt d)))) :
    let vEuc : Fin (d + 1) → EucSpace d := fun i ↦ e ⟨((eqv i).1 : EucSpace (d + 1)) - c, hv_W i⟩
    c + (e.symm (tupleMinicenter vEuc) : EucSpace (d + 1)) = Metric.circumcenter hne hbdd := by
  intro vEuc; let S := Subtype.val '' (σ : Set (SpherePt d)); let m := tupleMinicenter vEuc
  have hv_eq : ∀ i, c + (e.symm (vEuc i) : EucSpace (d + 1)) = ((eqv i).1 : EucSpace (d + 1)) :=
    fun i ↦ by dsimp only [vEuc]; rw [e.symm_apply_apply]; simp
  have hx_dist : ∀ i, dist (c + (e.symm m : EucSpace (d + 1))) ((eqv i).1 : EucSpace (d + 1)) =
      dist m (vEuc i) := fun i ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← hv_eq i, show c + (e.symm m : EucSpace (d + 1)) -
      (c + (e.symm (vEuc i) : EucSpace (d + 1))) = (e.symm (m - vEuc i) : EucSpace (d + 1)) by
        rw [map_sub, Submodule.coe_sub]; abel, Submodule.norm_coe, e.symm.norm_map]
  have hbdd_v := (Set.finite_range vEuc).isCompact.isBounded
  have hrad_x : Metric.circumradius S (c + (e.symm m : EucSpace (d + 1))) =
      Metric.circumradius (Set.range vEuc) m := by
    refine le_antisymm (Metric.circumradius_le hne ?_)
      (Metric.circumradius_le (Set.range_nonempty vEuc) ?_)
    · rintro _ ⟨v, hvσ, rfl⟩; let i := eqv.symm ⟨v, hvσ⟩
      rw [show (v : EucSpace (d + 1)) = ((eqv i).1 : EucSpace (d + 1)) by simp [i], hx_dist i]
      exact Metric.dist_le_circumradius hbdd_v (Set.mem_range_self i) m
    · rintro _ ⟨i, rfl⟩; rw [← hx_dist i]
      exact Metric.dist_le_circumradius hbdd ⟨(eqv i).1, (eqv i).2, rfl⟩ _
  refine Metric.eq_circumcenter_of_isCircumcenter hne hbdd
    (Metric.isCircumcenter_iff.mpr fun z ↦ ?_)
  let zW : W := ⟨W.starProjection (z - c), Submodule.starProjection_apply_mem W (z - c)⟩
  have hz_le : ∀ i, dist (e zW) (vEuc i) ≤ dist z ((eqv i).1 : EucSpace (d + 1)) := fun i ↦ by
    have horth := Submodule.starProjection_inner_eq_zero (z - c) _
      (W.sub_mem zW.2 (e.symm (vEuc i)).2)
    have hzw : ‖e zW - vEuc i‖ = ‖(zW : EucSpace (d + 1)) - (e.symm (vEuc i) : _)‖ := by
      rw [← e.symm.norm_map, map_sub, e.symm_apply_apply]; rfl
    have hsq : dist (e zW) (vEuc i) ^ 2 ≤ dist z ((eqv i).1 : EucSpace (d + 1)) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, show z - ((eqv i).1 : EucSpace (d + 1)) = ((z - c) -
        (zW : EucSpace (d + 1))) + ((zW : EucSpace (d + 1)) - (e.symm (vEuc i) : _)) by
          rw [← hv_eq i]; abel, norm_add_sq_real, horth, mul_zero, add_zero, hzw]
      linarith [sq_nonneg ‖(z - c) - (zW : EucSpace (d + 1))‖]
    nlinarith [dist_nonneg (x := e zW) (y := vEuc i),
      dist_nonneg (x := z) (y := ((eqv i).1 : EucSpace (d + 1)))]
  rw [hrad_x]; dsimp only [m]; rw [tupleMinicenter_def]
  refine (Metric.isCircumcenter_iff.mp
    (Metric.isCircumcenter_circumcenter (Set.range_nonempty vEuc) hbdd_v) (e zW)).trans
    (Metric.circumradius_le (Set.range_nonempty vEuc) ?_)
  rintro _ ⟨i, rfl⟩
  exact (hz_le i).trans (Metric.dist_le_circumradius hbdd ⟨(eqv i).1, (eqv i).2, rfl⟩ z)

private lemma lift_comb_eq {d : ℕ} {W : Submodule ℝ (EucSpace (d + 1))} (e : W ≃ₗᵢ[ℝ] EucSpace d)
    (c : EucSpace (d + 1)) {vσ : Fin (d + 1) → EucSpace (d + 1)} (hv_W : ∀ i, vσ i - c ∈ W)
    {lam : Fin (d + 1) → ℝ} (hlam1 : ∑ i, lam i = 1) :
    c + (e.symm (∑ i : Fin (d + 1), lam i • e ⟨vσ i - c, hv_W i⟩) : EucSpace (d + 1)) =
      ∑ i : Fin (d + 1), lam i • vσ i := by
  have hsum_W : e.symm (∑ i, lam i • e ⟨vσ i - c, hv_W i⟩) =
      ∑ i, lam i • (⟨vσ i - c, hv_W i⟩ : W) := by simp [map_sum, map_smul]
  rw [hsum_W, Submodule.coe_sum]; simp only [Submodule.coe_smul_of_tower, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul, hlam1, one_smul]; abel

private lemma lift_avg_eq {d m : ℕ} {W : Submodule ℝ (EucSpace (d + 1))}
    (e : W ≃ₗᵢ[ℝ] EucSpace d) (c : EucSpace (d + 1)) (hm : (m : ℝ) ≠ 0)
    {u : Fin m → EucSpace (d + 1)} (hu_W : ∀ ℓ, u ℓ - c ∈ W) :
    c + (e.symm ((m : ℝ)⁻¹ • ∑ ℓ : Fin m, e ⟨u ℓ - c, hu_W ℓ⟩) : EucSpace (d + 1)) =
      (m : ℝ)⁻¹ • ∑ ℓ : Fin m, u ℓ := by
  rw [show e.symm ((m : ℝ)⁻¹ • ∑ ℓ, e ⟨u ℓ - c, hu_W ℓ⟩) =
    (m : ℝ)⁻¹ • ∑ ℓ, (⟨u ℓ - c, hu_W ℓ⟩ : W) by simp [map_smul, map_sum],
    Submodule.coe_smul_of_tower, Submodule.coe_sum, Finset.sum_sub_distrib, smul_sub,
    show (m : ℝ)⁻¹ • ∑ _ℓ : Fin m, c = c by rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm]]; abel

private lemma range_eqv_val {d : ℕ} {σ : Finset (SpherePt d)} (eqv : Fin (d + 1) ≃ σ) :
    Set.range (fun i : Fin (d + 1) ↦ ((eqv i).1 : EucSpace (d + 1))) =
      Subtype.val '' (σ : Set (SpherePt d)) :=
  Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨(eqv i).1, (eqv i).2, hi⟩,
    fun ⟨v, hv, hzv⟩ ↦ ⟨eqv.symm ⟨v, hv⟩, by simp [hzv]⟩⟩

private lemma lift_convexHull {d : ℕ} {W : Submodule ℝ (EucSpace (d + 1))}
    (e : W ≃ₗᵢ[ℝ] EucSpace d) (c : EucSpace (d + 1)) {σ : Finset (SpherePt d)}
    (eqv : Fin (d + 1) ≃ σ) (hv_W : ∀ i, ((eqv i).1 : EucSpace (d + 1)) - c ∈ W)
    {xEuc : EucSpace d} (hx : xEuc ∈ convexHull ℝ
      (Set.range fun i ↦ e ⟨((eqv i).1 : EucSpace (d + 1)) - c, hv_W i⟩)) :
    c + (e.symm xEuc : EucSpace (d + 1)) ∈
      convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) := by
  obtain ⟨mu, hmu0, hmu1, hx_comb⟩ := mem_convexHull_range_iff_approx.mp hx
  rw [← range_eqv_val eqv, mem_convexHull_range_iff_approx]
  exact ⟨mu, hmu0, hmu1, hx_comb ▸ (lift_comb_eq e c hv_W hmu1).symm⟩

private lemma mem_delaunayRefine_of_facetSteiner {d : ℕ} {scheme : RefinementScheme}
    {X σ : Finset (SpherePt d)} (hσ : IsSphericalDelaunayFacet X σ) {x : EucSpace (d + 1)}
    (hx_st : x ∈ facetEuclideanSteinerSet scheme σ) (hx : x ≠ 0)
    (hnot : ∀ k, scheme = .edgewise k → radialProjSphere x hx ∉ X) :
    radialProjSphere x hx ∈ delaunayRefine scheme X :=
  delaunayRefine_def scheme X ▸ Finset.mem_union.mpr (Or.inr
    (mem_sphericalSteinerPoints_iff.mpr ⟨⟨σ, hσ, x, hx_st, hx, rfl⟩, hnot⟩))

private lemma steinerPoint_lift_convexHull_and_refine {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} {X σ : Finset (SpherePt d)}
    (hσ : IsSphericalDelaunayFacet X σ) (hσX : σ ⊆ X) (hσ_card : σ.card = d + 1)
    (W : Submodule ℝ (EucSpace (d + 1))) (e : W ≃ₗᵢ[ℝ] EucSpace d) (c : EucSpace (d + 1))
    (eqv : Fin (d + 1) ≃ σ) (hv_W : ∀ i : Fin (d + 1), ((eqv i).1 : EucSpace (d + 1)) - c ∈ W)
    {xEuc : EucSpace d}
    (hxEuc : xEuc ∈ Set.range (fun i ↦ e ⟨((eqv i).1 : EucSpace (d + 1)) - c, hv_W i⟩) ∪
      euclideanSteinerPoints scheme (fun i ↦ e ⟨((eqv i).1 : EucSpace (d + 1)) - c, hv_W i⟩)) :
    let x : EucSpace (d + 1) := c + (e.symm xEuc : EucSpace (d + 1))
    x ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) ∧
      (∀ (hx : x ≠ 0), radialProjSphere x hx ∈ delaunayRefine scheme X) := by
  classical
  let vσ : Fin (d + 1) → EucSpace (d + 1) := fun i ↦ ((eqv i).1 : EucSpace (d + 1))
  let vEuc : Fin (d + 1) → EucSpace d := fun i ↦ e ⟨vσ i - c, hv_W i⟩
  let x : EucSpace (d + 1) := c + (e.symm xEuc : EucSpace (d + 1))
  have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
  rcases hxEuc with ⟨i₀, hi₀⟩ | hx_st
  · refine ⟨lift_convexHull e c eqv hv_W (subset_convexHull ℝ _ ⟨i₀, hi₀⟩), fun hx ↦ ?_⟩
    have hx_eq : x = vσ i₀ := by
      dsimp only [x]; rw [← hi₀]; dsimp only [vEuc]; rw [e.symm_apply_apply]; simp [vσ]
    rw [show radialProjSphere x hx = (eqv i₀).1 from
      Subtype.ext (by simp [coe_radialProjSphere, radialProj_apply, hx_eq, vσ])]
    exact subset_delaunayRefine scheme X (hσX (eqv i₀).2)
  · cases scheme with
    | minicenter =>
      rw [euclideanSteinerPoints_minicenter, Set.mem_singleton_iff] at hx_st
      refine ⟨lift_convexHull e c eqv hv_W (hx_st ▸ tupleMinicenter_mem_convexHull vEuc),
        fun hx ↦ mem_delaunayRefine_of_facetSteiner hσ ?_ hx (fun _ h ↦ by cases h)⟩
      rw [facetEuclideanSteinerSet_def]; dsimp only; rw [dite_eq_left hσ_ne,
        Set.mem_singleton_iff, hx_st]; exact c_add_coe_symm_tupleMinicenter_eq W e c eqv hv_W _ _
    | centroid =>
      rw [euclideanSteinerPoints_centroid, Set.mem_singleton_iff] at hx_st
      have h1 : ∑ _i : Fin (d + 1), ((d + 1 : ℝ))⁻¹ = 1 := by
        simp [Finset.sum_const, mul_inv_cancel₀ (by positivity : (d + 1 : ℝ) ≠ 0)]
      refine ⟨lift_convexHull e c eqv hv_W (mem_convexHull_range_iff_approx.mpr ⟨_, fun _ ↦
        by positivity, h1, by rw [hx_st, tupleCentroid_apply, Finset.smul_sum]⟩),
        fun hx ↦ mem_delaunayRefine_of_facetSteiner hσ ?_ hx (fun _ h ↦ by cases h)⟩
      rw [facetEuclideanSteinerSet_def]; dsimp only; rw [ite_eq_left hσ_ne, Set.mem_singleton_iff,
        hx_st, tupleCentroid_apply, show ((d + 1 : ℝ))⁻¹ = ((d + 1 : ℕ) : ℝ)⁻¹ by push_cast; rfl,
        lift_avg_eq e c (by positivity) hv_W, hσ_card]
      exact congrArg (((d + 1 : ℕ) : ℝ)⁻¹ • ·) ((Equiv.sum_comp eqv (fun v : σ ↦
        (v.1 : EucSpace (d + 1)))).trans (Finset.sum_coe_sort σ fun v ↦ (v : EucSpace (d + 1))))
    | barycentric =>
      rw [euclideanSteinerPoints_barycentric] at hx_st; rcases hx_st with ⟨R, hR2, hxR⟩
      have hR_ne : (R.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : R.card ≠ 0)
      have h1 : ∑ i : Fin (d + 1), (if i ∈ R then (R.card : ℝ)⁻¹ else 0) = 1 := by
        simp [Finset.sum_ite_mem, Finset.sum_const, mul_inv_cancel₀ hR_ne]
      have hxEuc_sum : xEuc = ∑ i : Fin (d + 1), (if i ∈ R then (R.card : ℝ)⁻¹ else 0) • vEuc i :=
        by rw [hxR]; simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.smul_sum]; rfl
      refine ⟨lift_convexHull e c eqv hv_W (mem_convexHull_range_iff_approx.mpr ⟨_, fun i ↦ by
        split_ifs <;> positivity, h1, hxEuc_sum.symm⟩), fun hx ↦
          mem_delaunayRefine_of_facetSteiner hσ ?_ hx (fun _ h ↦ by cases h)⟩
      have hinj : Function.Injective (fun i : Fin (d + 1) ↦ (eqv i).1) :=
        Subtype.val_injective.comp eqv.injective
      rw [facetEuclideanSteinerSet_def]; refine ⟨R.image (fun i ↦ (eqv i).1),
        fun v hv ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (eqv i).2,
        (Finset.card_image_of_injective R hinj).symm ▸ hR2, ?_⟩
      rw [hxEuc_sum, lift_comb_eq e c hv_W h1]
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
      rw [Finset.card_image_of_injective R hinj, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    | edgewise k =>
      rw [euclideanSteinerPoints_edgewise] at hx_st; rcases hx_st.1 with ⟨u_idx, hxu⟩
      have hk := RefinementScheme.valid_edgewise_iff.mp hvalid
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      refine ⟨lift_convexHull e c eqv hv_W (by
        have h1 : ∑ _ℓ : Fin k, (k : ℝ)⁻¹ = 1 := by simp [Finset.sum_const, mul_inv_cancel₀ hk_ne]
        have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin k))
          (w := fun _ ↦ (k : ℝ)⁻¹) (fun _ _ ↦ by positivity) (by rw [h1]; exact zero_lt_one)
          (z := fun ℓ ↦ vEuc (u_idx ℓ)) (fun ℓ _ ↦ Set.mem_range_self (u_idx ℓ))
        rw [Finset.centerMass_eq_of_sum_1 _ _ h1, ← Finset.smul_sum] at hcm
        exact hxu ▸ hcm), fun hx ↦ ?_⟩
      by_cases hx_in_X : radialProjSphere x hx ∈ X
      · exact subset_delaunayRefine (.edgewise k) X hx_in_X
      · refine mem_delaunayRefine_of_facetSteiner hσ ?_ hx (fun _ _ ↦ hx_in_X)
        rw [facetEuclideanSteinerSet_def]
        refine ⟨⟨fun ℓ ↦ (eqv (u_idx ℓ)).1, fun ℓ ↦ (eqv (u_idx ℓ)).2, ?_⟩, ?_⟩
        · dsimp only [x]; rw [hxu]; exact lift_avg_eq e c hk_ne (fun ℓ ↦ hv_W (u_idx ℓ))
        · rintro ⟨v, hvσ, hvx⟩; have hx_eq_v : x = (v : EucSpace (d + 1)) := hvx.symm
          exact hx_in_X ((Subtype.ext (by simp [coe_radialProjSphere, radialProj_apply, hx_eq_v]) :
            radialProjSphere x hx = v) ▸ hσX hvσ)

/-! ### Theorem 2: Global Spherical Contraction -/

/-- **Theorem 2**: for every valid refinement scheme `scheme`,
$d \ge 2$, and $X \subset S^d$ with $\mathrm{cov\,rad}(X) \le \pi / 3$,
$\mathrm{cov\,rad}(\mathrm{delaunayRefine}\,\mathrm{scheme}\,X) \le
\mathrm{contractionFactor}\,\mathrm{scheme}\,X \cdot \mathrm{cov\,rad}(X)$. -/
theorem sphericalCoveringRadius_delaunayRefine_le {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X ≤ Real.pi / 3) :
    sphericalCoveringRadius (delaunayRefine scheme X) ≤
      contractionFactor scheme X * sphericalCoveringRadius X := by
  classical
  have hcov_lt := hcov.trans_lt (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2)
  have hX : IsAdmissible X := isAdmissible_iff_coveringRadius_lt_pi_div_two.mpr hcov_lt
  rw [sphericalCoveringRadius_le_iff (hX.nonempty.mono (subset_delaunayRefine scheme X))]
  intro y_tilde
  obtain ⟨σ, hσ, y, hy_σ, _, hy_proj⟩ := exists_delaunayFacet_radialProjSphere_eq hX y_tilde
  obtain ⟨hσX, hσ_card, _, u, r, hr0, hdist, hdisj⟩ := isSphericalDelaunayFacet_iff.mp hσ
  obtain ⟨hcirc, hr_le_cov, hr_lt_pi2, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ hr0 hdist hdisj
  let c : EucSpace (d + 1) := Real.cos r • (u : EucSpace (d + 1))
  let W : Submodule ℝ (EucSpace (d + 1)) := (ℝ ∙ (u : EucSpace (d + 1)))ᗮ
  have hfr_W : Module.finrank ℝ W = d := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EucSpace (d + 1)))
    rw [finrank_span_singleton (fun h ↦ by
        have hp := norm_coe_spherePt u; rw [h, norm_zero] at hp; exact zero_ne_one hp),
      finrank_euclideanSpace_fin] at this
    dsimp only [W]; omega
  let e : W ≃ₗᵢ[ℝ] EucSpace d := ((stdOrthonormalBasis ℝ W).reindex (finCongr hfr_W)).repr
  have hv_inner : ∀ v ∈ σ, ⟪(u : EucSpace (d + 1)), (v : EucSpace (d + 1))⟫ = Real.cos r :=
    fun v hv ↦ by rw [← TauCeti.cos_sphereDist u v, hdist v hv]
  have hz_inner : ∀ z ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))),
      ⟪(u : EucSpace (d + 1)), z⟫ = Real.cos r := fun z hz ↦ by
    change z ∈ {w : EucSpace (d + 1) | ⟪(u : EucSpace (d + 1)), w⟫ = Real.cos r}
    refine convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact hv_inner v hv)
      (fun a ha b hb t₁ t₂ _ _ ht12 ↦ by
        dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]
        linear_combination Real.cos r * ht12) hz
  have hmem_W : ∀ z : EucSpace (d + 1), ⟪(u : EucSpace (d + 1)), z⟫ = Real.cos r → z - c ∈ W :=
    fun z hz ↦ by dsimp only [W]; rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, hz]; simp [c, inner_smul_right]
  let eqv : Fin (d + 1) ≃ σ := (Fintype.equivFinOfCardEq
    (show Fintype.card σ = d + 1 by rw [Fintype.card_coe]; exact hσ_card)).symm
  let vσ : Fin (d + 1) → EucSpace (d + 1) := fun i ↦ ((eqv i).1 : EucSpace (d + 1))
  have hvσ_W : ∀ i, vσ i - c ∈ W := fun i ↦ hmem_W (vσ i) (hv_inner (eqv i).1 (eqv i).2)
  let vEuc : Fin (d + 1) → EucSpace d := fun i ↦ e ⟨vσ i - c, hvσ_W i⟩
  have hsin_nn : 0 ≤ Real.sin r :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [Real.pi_pos])
  have hv_ball : ∀ i : Fin (d + 1), ‖vEuc i - (0 : EucSpace d)‖ ≤ Real.sin r := fun i ↦ by
    rw [sub_zero, show ‖vEuc i‖ = ‖vσ i - c‖ from by dsimp only [vEuc]; rw [e.norm_map]; rfl]
    have hsq : ‖vσ i - c‖ ^ 2 = Real.sin r ^ 2 := by
      rw [norm_sub_sq_real, norm_coe_spherePt, norm_smul, Real.norm_eq_abs, norm_coe_spherePt,
        mul_one, sq_abs, inner_smul_right, real_inner_comm, hv_inner (eqv i).1 (eqv i).2]
      linarith [Real.sin_sq_add_cos_sq r]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) hsin_nn).mp hsq)
  have hy_W : y - c ∈ W := hmem_W y (hz_inner y hy_σ); let yEuc : EucSpace d := e ⟨y - c, hy_W⟩
  have hyEuc_conv : yEuc ∈ convexHull ℝ (Set.range vEuc) := by
    rw [← range_eqv_val eqv, mem_convexHull_range_iff_approx] at hy_σ
    obtain ⟨lam, hlam0, hlam1, hy_comb⟩ := hy_σ; rw [mem_convexHull_range_iff_approx]
    refine ⟨lam, hlam0, hlam1, ?_⟩
    have hsum_sub : ∑ i : Fin (d + 1), lam i • (⟨vσ i - c, hvσ_W i⟩ : W) = ⟨y - c, hy_W⟩ := by
      ext1; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hlam1, one_smul, ← hy_comb]; rfl
    rw [show ∑ i, lam i • vEuc i = e (∑ i, lam i • (⟨vσ i - c, hvσ_W i⟩ : W)) by
      simp only [vEuc, map_sum, map_smul], hsum_sub]
  obtain ⟨xEuc, hxEuc_mem, hxEuc_dist⟩ :=
    steiner_covering_ball hvalid hd vEuc 0 hsin_nn hv_ball hyEuc_conv
  let x : EucSpace (d + 1) := c + (e.symm xEuc : EucSpace (d + 1))
  obtain ⟨hx_σ, hx_refine⟩ :=
    steinerPoint_lift_convexHull_and_refine hvalid hσ hσX hσ_card W e c eqv hvσ_W hxEuc_mem
  have hx_ne : x ≠ 0 := by
    have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt_pi2⟩
    obtain ⟨hcos_le, _, _⟩ := norm_radialProj_sub_le_of_sphericalCircumradius
      hσ_card.le (hcirc ▸ hr_lt_pi2) hx_σ hx_σ
    rw [hcirc] at hcos_le; exact norm_pos_iff.mp (hcos_pos.trans_le hcos_le)
  let x_tilde : SpherePt d := radialProjSphere x hx_ne
  have hnorm_xy : ‖x - y‖ = ‖xEuc - yEuc‖ := by
    have hy_eq : y = c + (e.symm yEuc : EucSpace (d + 1)) := by
      dsimp only [yEuc]; rw [e.symm_apply_apply]; module
    rw [show x - y = (e.symm (xEuc - yEuc) : EucSpace (d + 1)) by
      dsimp only [x]; rw [hy_eq, map_sub, Submodule.coe_sub]; abel]
    exact e.symm.norm_map _
  have hrad_dist : ‖(x_tilde : EucSpace (d + 1)) - (y_tilde : EucSpace (d + 1))‖ ≤
      (1 / Real.cos r) * (coveringAlpha scheme d * Real.sin r) := by
    rw [show (x_tilde : EucSpace (d + 1)) = radialProj x from coe_radialProjSphere x hx_ne,
      show (y_tilde : EucSpace (d + 1)) = radialProj y from by rw [← hy_proj, coe_radialProjSphere]]
    have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt_pi2⟩
    obtain ⟨_, _, hlem2⟩ := norm_radialProj_sub_le_of_sphericalCircumradius
      hσ_card.le (hcirc ▸ hr_lt_pi2) hx_σ hy_σ
    exact (hcirc ▸ hlem2).trans (mul_le_mul_of_nonneg_left (hnorm_xy ▸ hxEuc_dist) (by positivity))
  let R := sphericalCoveringRadius X
  have htan_le : Real.sin r / Real.cos r ≤ Real.sin R / Real.cos R := div_le_div₀
    (Real.sin_nonneg_of_nonneg_of_le_pi (sphericalCoveringRadius_nonneg X) (by
      linarith [Real.pi_pos])) (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos],
        hr_lt_pi2.le⟩ ⟨by linarith [Real.pi_pos], hcov_lt.le⟩ hr_le_cov) (cos_covRad_pos hcov_lt)
    (Real.strictAntiOn_cos.antitoneOn ⟨hr0, hr_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨sphericalCoveringRadius_nonneg X, hcov_lt.le.trans (by linarith [Real.pi_pos])⟩ hr_le_cov)
  have hchord_le : ‖(x_tilde : EucSpace (d + 1)) - (y_tilde : EucSpace (d + 1))‖ ≤
      contractionFactor scheme X * Real.sin R := by
    rw [contractionFactor_def, div_mul_eq_mul_div, mul_div_assoc]
    exact hrad_dist.trans (by
      rw [mul_comm (1 / Real.cos r), mul_assoc, one_div, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left htan_le (coveringAlpha_pos hvalid hd).le)
  exact ⟨x_tilde, hx_refine hx_ne, sphereDist_le_mul_of_norm_sub_le
    (sphericalCoveringRadius_nonneg X) hcov_lt.le (contractionFactor_pos hvalid hd hcov_lt).le
    (contractionFactor_lt_two hvalid hd hcov).le hchord_le⟩

/-! ### Corollary 1: Iterated Delaunay Refinement -/

/-- Every iterate $X_n$ contains $X_0$. -/
theorem subset_iteratedDelaunayRefine {d : ℕ} (scheme : RefinementScheme)
    (X₀ : Finset (SpherePt d)) (n : ℕ) : X₀ ⊆ iteratedDelaunayRefine scheme X₀ n := by
  induction n with
  | zero => rw [iteratedDelaunayRefine_zero]
  | succ k ih => rw [iteratedDelaunayRefine_succ]; exact ih.trans (subset_delaunayRefine scheme _)

private lemma contractionFactor_iterated_le {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X₀ : Finset (SpherePt d)}
    (hcov₀ : sphericalCoveringRadius X₀ < Real.pi / 2) (n : ℕ) :
    contractionFactor scheme (iteratedDelaunayRefine scheme X₀ n) ≤
      contractionFactor scheme X₀ := by
  have hcov_le := sphericalCoveringRadius_anti (subset_iteratedDelaunayRefine scheme X₀ n)
  have hpi : sphericalCoveringRadius X₀ ≤ Real.pi := hcov₀.le.trans (by linarith [Real.pi_pos])
  rw [contractionFactor_def, contractionFactor_def]
  exact div_le_div_of_nonneg_left (coveringAlpha_pos hvalid hd).le (cos_covRad_pos hcov₀)
    (Real.strictAntiOn_cos.antitoneOn ⟨sphericalCoveringRadius_nonneg _, hcov_le.trans hpi⟩
      ⟨sphericalCoveringRadius_nonneg X₀, hpi⟩ hcov_le)

/-- **Corollary 1 (`\label{cor:iterated_refinement}`, geometric covering decay)**:
$\mathrm{cov\,rad}(X_0) \le \pi / 3 \implies \mathrm{cov\,rad}(X_n) \le
\tilde{\alpha}_0^n \mathrm{cov\,rad}(X_0)$. -/
theorem sphericalCoveringRadius_iteratedDelaunayRefine_le {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X₀ : Finset (SpherePt d)}
    (hcov₀ : sphericalCoveringRadius X₀ ≤ Real.pi / 3) (n : ℕ) :
    sphericalCoveringRadius (iteratedDelaunayRefine scheme X₀ n) ≤
      contractionFactor scheme X₀ ^ n * sphericalCoveringRadius X₀ := by
  have hcov₀_lt := hcov₀.trans_lt (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2)
  have hc₀_nn := (contractionFactor_pos hvalid hd hcov₀_lt).le
  induction n with
  | zero => simp
  | succ k ih =>
    let Xk := iteratedDelaunayRefine scheme X₀ k
    have hcov_k :=
      (sphericalCoveringRadius_anti (subset_iteratedDelaunayRefine scheme X₀ k)).trans hcov₀
    rw [iteratedDelaunayRefine_succ]
    calc sphericalCoveringRadius (delaunayRefine scheme Xk)
        ≤ contractionFactor scheme Xk * sphericalCoveringRadius Xk :=
          sphericalCoveringRadius_delaunayRefine_le hvalid hd hcov_k
      _ ≤ contractionFactor scheme X₀ * sphericalCoveringRadius Xk := mul_le_mul_of_nonneg_right
          (contractionFactor_iterated_le hvalid hd hcov₀_lt k) (sphericalCoveringRadius_nonneg Xk)
      _ ≤ contractionFactor scheme X₀ * (contractionFactor scheme X₀ ^ k *
            sphericalCoveringRadius X₀) := mul_le_mul_of_nonneg_left ih hc₀_nn
      _ = contractionFactor scheme X₀ ^ (k + 1) * sphericalCoveringRadius X₀ := by ring

/-- **Corollary 1 (`\label{cor:iterated_refinement}`, covering-radius limit)**:
$\mathrm{cov\,rad}(X_0) \le \pi / 3$ and $\tilde{\alpha}_0 < 1 \implies$
$\mathrm{cov\,rad}(X_n) \to 0$. -/
theorem tendsto_coveringRadius_iteratedDelaunayRefine_zero {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X₀ : Finset (SpherePt d)}
    (hcov₀ : sphericalCoveringRadius X₀ ≤ Real.pi / 3) (hct : contractionFactor scheme X₀ < 1) :
    Filter.Tendsto (fun n ↦ sphericalCoveringRadius (iteratedDelaunayRefine scheme X₀ n))
      Filter.atTop (𝓝 0) :=
  have hc₀_nn := (contractionFactor_pos hvalid hd (hcov₀.trans_lt (by linarith [Real.pi_pos]))).le
  have hpow : Filter.Tendsto (fun n ↦ contractionFactor scheme X₀ ^ n * sphericalCoveringRadius X₀)
      Filter.atTop (𝓝 0) := by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀_nn hct).mul tendsto_const_nhds
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ sphericalCoveringRadius_nonneg _)
    (fun n ↦ sphericalCoveringRadius_iteratedDelaunayRefine_le hvalid hd hcov₀ n)

private lemma isAdmissible_iterated {d : ℕ} (scheme : RefinementScheme)
    {X₀ : Finset (SpherePt d)} (hcov₀ : sphericalCoveringRadius X₀ ≤ Real.pi / 3) (n : ℕ) :
    IsAdmissible (iteratedDelaunayRefine scheme X₀ n) :=
  isAdmissible_iff_coveringRadius_lt_pi_div_two.mpr ((sphericalCoveringRadius_anti
    (subset_iteratedDelaunayRefine scheme X₀ n)).trans_lt
      (hcov₀.trans_lt (by linarith [Real.pi_pos])))

/-- **Corollary 1 (`\label{cor:iterated_refinement}`, maximal-circumradius limit)**:
$\mathrm{cov\,rad}(X_0) \le \pi / 3$ and $\tilde{\alpha}_0 < 1 \implies$
$\mathrm{max\,circ}(\mathrm{Del}(X_n)) \to 0$. -/
theorem tendsto_maxCircumradius_iteratedDelaunayRefine_zero {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X₀ : Finset (SpherePt d)}
    (hcov₀ : sphericalCoveringRadius X₀ ≤ Real.pi / 3) (hct : contractionFactor scheme X₀ < 1) :
    Filter.Tendsto (fun n ↦ maxCircumradius (iteratedDelaunayRefine scheme X₀ n))
      Filter.atTop (𝓝 0) :=
  (tendsto_coveringRadius_iteratedDelaunayRefine_zero hvalid hd hcov₀ hct).congr fun n ↦
    (maxCircumradius_eq_sphericalCoveringRadius (isAdmissible_iterated scheme hcov₀ n)).symm

/-- **Corollary 1 (`\label{cor:iterated_refinement}`, maximal-diameter limit)**:
$\mathrm{cov\,rad}(X_0) \le \pi / 3$ and $\tilde{\alpha}_0 < 1 \implies$
$\mathrm{max\,diam}(\mathrm{Del}(X_n)) \to 0$. -/
theorem tendsto_maxDiameter_iteratedDelaunayRefine_zero {scheme : RefinementScheme}
    (hvalid : scheme.Valid) {d : ℕ} (hd : 2 ≤ d) {X₀ : Finset (SpherePt d)}
    (hcov₀ : sphericalCoveringRadius X₀ ≤ Real.pi / 3) (hct : contractionFactor scheme X₀ < 1) :
    Filter.Tendsto (fun n ↦ maxDiameter (sphericalDelaunay (iteratedDelaunayRefine scheme X₀ n)))
      Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_coveringRadius_iteratedDelaunayRefine_zero hvalid hd hcov₀ hct))
    (fun n ↦ (maxDiameter_sphericalDelaunay_le (isAdmissible_iterated scheme hcov₀ n)).1)
    (fun n ↦ (maxDiameter_sphericalDelaunay_le (isAdmissible_iterated scheme hcov₀ n)).2)

/-! ### Non-Vacuity Intended-Domain Witness on $S^2$: Regular Octahedron -/

private noncomputable def spherePt2OfSqSum {f : Fin 3 → ℝ}
    (hf : ∑ i : Fin 3, (f i) ^ 2 = 1) : SpherePt 2 :=
  ⟨WithLp.toLp 2 f, mem_sphere_zero_iff_norm.mpr <| by
    have hsq : ‖(WithLp.toLp 2 f : EucSpace 3)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simpa [sq] using hf
    nlinarith [norm_nonneg (WithLp.toLp 2 f : EucSpace 3)]⟩

private noncomputable def octahedronPt (p : Fin 3 × Bool) : SpherePt 2 :=
  spherePt2OfSqSum (f := Pi.single p.1 (if p.2 then (1 : ℝ) else -1)) (by
    rw [Finset.sum_eq_single p.1 (fun j _ hj ↦ by simp [hj]) (by simp)]; cases p.2 <;> norm_num)

private lemma octahedronPt_injective : Function.Injective octahedronPt := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hc := congrFun (congrArg (fun x : SpherePt 2 ↦ (x : EucSpace 3).ofLp) h) i₁
  simp only [octahedronPt, spherePt2OfSqSum, Pi.single_apply] at hc
  have hi : i₁ = i₂ := by
    by_contra hne; rw [ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim] at hc
    simp only [↓reduceIte] at hc; cases b₁ <;> norm_num at hc
  subst hi; simp only [↓reduceIte] at hc; cases b₁ <;> cases b₂ <;> norm_num at hc <;> rfl

/-- The $6$ vertices $\{\pm e_0, \pm e_1, \pm e_2\} \subset S^2$ of the regular octahedron. -/
noncomputable def octahedronVertices : Finset (SpherePt 2) := Finset.univ.image octahedronPt

/-- The regular octahedron vertex set has cardinality $6$. -/
theorem octahedronVertices_card : octahedronVertices.card = 6 := by
  change (Finset.univ.image octahedronPt).card = 6
  rw [Finset.card_image_of_injective _ octahedronPt_injective, Finset.card_univ]; decide

private lemma octahedronPt_inner (i : Fin 3) (b : Bool) (y : SpherePt 2) :
    ⟪(octahedronPt (i, b) : EucSpace 3), (y : EucSpace 3)⟫ =
      (if b then (1 : ℝ) else -1) * (y : EucSpace 3).ofLp i := by
  rw [PiLp.inner_apply]; simp only [octahedronPt, spherePt2OfSqSum, RCLike.inner_apply,
    conj_trivial, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp [mul_comm]

/-- Upper bound $\mathrm{cov\,rad}(\mathrm{octahedronVertices}) \le \arccos(1 / \sqrt{3})$. -/
theorem octahedronVertices_coveringRadius_le :
    sphericalCoveringRadius octahedronVertices ≤ Real.arccos (1 / Real.sqrt 3) := by
  rw [sphericalCoveringRadius_le_iff (by rw [← Finset.card_pos, octahedronVertices_card]; omega)]
  intro y
  have hy_sum : ∑ i : Fin 3, ((y : EucSpace 3).ofLp i) ^ 2 = 1 := by
    have hsq : ‖(y : EucSpace 3)‖ ^ 2 = 1 := by rw [norm_coe_spherePt, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq; simpa [sq] using hsq
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, 1 / Real.sqrt 3 ≤ |(y : EucSpace 3).ofLp i₀| := by
    by_contra! hlt; have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      have h1 : |(y : EucSpace 3).ofLp i| ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
        nlinarith [hlt i, abs_nonneg ((y : EucSpace 3).ofLp i)]
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    norm_num [Finset.sum_const, hy_sum] at hsum_lt
  refine ⟨octahedronPt (i₀, decide (0 ≤ (y : EucSpace 3).ofLp i₀)),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [TauCeti.sphereDist_def, octahedronPt_inner]; refine Real.arccos_le_arccos ?_
  by_cases h : 0 ≤ (y : EucSpace 3).ofLp i₀
  · simpa [h, abs_of_nonneg h] using hi₀
  · simpa [h, abs_of_neg (lt_of_not_ge h)] using hi₀

/-- Exact covering radius of `octahedronVertices` ($\arccos(1 / \sqrt{3})$). -/
theorem octahedronVertices_coveringRadius_eq :
    sphericalCoveringRadius octahedronVertices = Real.arccos (1 / Real.sqrt 3) := by
  refine le_antisymm octahedronVertices_coveringRadius_le ?_
  let s3 : ℝ := 1 / Real.sqrt 3
  let yStar : SpherePt 2 := spherePt2OfSqSum (f := fun _ : Fin 3 ↦ s3) (by
    have hs3 : s3 ^ 2 = 1 / 3 := by dsimp [s3]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num [Finset.sum_const, hs3])
  obtain ⟨x, hx, hdist_le⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius
    (by rw [← Finset.card_pos, octahedronVertices_card]; omega) yStar
  change x ∈ Finset.univ.image octahedronPt at hx; obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
  exact (TauCeti.sphereDist_def (octahedronPt (i, b)) yStar ▸
    Real.arccos_le_arccos (show ⟪(octahedronPt (i, b) : EucSpace 3), (yStar : EucSpace 3)⟫ ≤ s3
      from by rw [octahedronPt_inner]; cases b <;> simp [yStar, spherePt2OfSqSum]
              linarith [show 0 ≤ s3 by positivity])).trans hdist_le

/-- The regular octahedron on $S^2$ satisfies $\mathrm{cov\,rad} < \pi / 3$ and admissibility. -/
theorem octahedronVertices_coveringRadius_lt_pi_div_three :
    sphericalCoveringRadius octahedronVertices < Real.pi / 3 ∧ IsAdmissible octahedronVertices :=
  have hlt : sphericalCoveringRadius octahedronVertices < Real.pi / 3 := by
    rw [octahedronVertices_coveringRadius_eq, show Real.pi / 3 = Real.arccos (1 / 2) from by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
    exact Real.arccos_lt_arccos (by norm_num) (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr
      (by norm_num)) ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
      ((div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.le_sqrt_of_sq_le (by norm_num)))
  ⟨hlt, isAdmissible_iff_coveringRadius_lt_pi_div_two.mpr (hlt.trans (by linarith [Real.pi_pos]))⟩

private lemma cos_coveringRadius_octahedronVertices :
    Real.cos (sphericalCoveringRadius octahedronVertices) = 1 / Real.sqrt 3 := by
  rw [octahedronVertices_coveringRadius_eq, Real.cos_arccos (by
    linarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)])
    ((div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.le_sqrt_of_sq_le (by norm_num)))]

/-- Exact contraction factor $\sqrt{3} / 2 < 1$ for barycentric refinement of the octahedron. -/
theorem contractionFactor_barycentric_octahedronVertices :
    contractionFactor .barycentric octahedronVertices = Real.sqrt 3 / 2 ∧
      contractionFactor .barycentric octahedronVertices < 1 :=
  have heq : contractionFactor .barycentric octahedronVertices = Real.sqrt 3 / 2 := by
    rw [contractionFactor_def, coveringAlpha_barycentric, cos_coveringRadius_octahedronVertices]
    field_simp
  ⟨heq, heq ▸ (div_lt_one zero_lt_two).mpr ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))⟩

/-- Exact contraction factor $\sqrt{3} / k < 1$ for $k$-edgewise ($k \ge 2$) refinement of the
octahedron on $S^2$. -/
theorem contractionFactor_edgewise_octahedronVertices {k : ℕ} (hk : 2 ≤ k) :
    contractionFactor (.edgewise k) octahedronVertices = Real.sqrt 3 / (k : ℝ) ∧
      contractionFactor (.edgewise k) octahedronVertices < 1 :=
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have halpha : coveringAlpha (.edgewise k) 2 = 1 / (k : ℝ) := by
    rw [coveringAlpha_edgewise, caratheodoryBound_def]; dsimp only
    rw [show min k ((2 + 1) / 2) = 1 from min_eq_right (by omega),
      show (((1 : ℕ) : ℝ) * ((2 + 1 - 1 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) * (k : ℝ) ^ 2) =
        (1 / (k : ℝ)) ^ 2 by norm_num; field_simp, Real.sqrt_sq (by positivity)]
  have heq : contractionFactor (.edgewise k) octahedronVertices = Real.sqrt 3 / (k : ℝ) := by
    rw [contractionFactor_def, halpha, cos_coveringRadius_octahedronVertices]; field_simp
  ⟨heq, heq ▸ (div_lt_one hk_pos).mpr
    (((Real.sqrt_lt' (by norm_num)).mpr (by norm_num) : Real.sqrt 3 < 2).trans_le
      (by exact_mod_cast hk))⟩

/-- Intended-domain non-vacuity witness: on `octahedronVertices ⊂ S^2`, `.barycentric` and
`.edgewise k` ($k \ge 2$) satisfy all joint hypotheses of Theorem 2 and Corollary 1. -/
theorem octahedronVertices_contraction_witness {scheme : RefinementScheme}
    (hscheme : scheme = .barycentric ∨ ∃ k : ℕ, 2 ≤ k ∧ scheme = .edgewise k) :
    scheme.Valid ∧ sphericalCoveringRadius octahedronVertices ≤ Real.pi / 3 ∧
      contractionFactor scheme octahedronVertices < 1 ∧
      sphericalCoveringRadius (delaunayRefine scheme octahedronVertices) ≤
        contractionFactor scheme octahedronVertices * sphericalCoveringRadius octahedronVertices ∧
      Filter.Tendsto (fun n ↦ sphericalCoveringRadius
        (iteratedDelaunayRefine scheme octahedronVertices n)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n ↦ maxDiameter (sphericalDelaunay
        (iteratedDelaunayRefine scheme octahedronVertices n))) Filter.atTop (𝓝 0) := by
  have hcov := octahedronVertices_coveringRadius_lt_pi_div_three.1.le
  obtain ⟨hv, hc⟩ : scheme.Valid ∧ contractionFactor scheme octahedronVertices < 1 := by
    rcases hscheme with rfl | ⟨k, hk, rfl⟩
    · exact ⟨RefinementScheme.valid_barycentric,
        contractionFactor_barycentric_octahedronVertices.2⟩
    · exact ⟨RefinementScheme.valid_edgewise_iff.mpr hk,
        (contractionFactor_edgewise_octahedronVertices hk).2⟩
  exact ⟨hv, hcov, hc, sphericalCoveringRadius_delaunayRefine_le hv le_rfl hcov,
    tendsto_coveringRadius_iteratedDelaunayRefine_zero hv le_rfl hcov hc,
    tendsto_maxDiameter_iteratedDelaunayRefine_zero hv le_rfl hcov hc⟩

end Papers.arxiv_2606_25854
