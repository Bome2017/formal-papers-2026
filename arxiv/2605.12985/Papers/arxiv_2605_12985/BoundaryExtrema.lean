module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommy Murphy, Kevin Tran, "An optimization
   problem for triangles", arXiv:2605.12985, https://arxiv.org/abs/2605.12985. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12985/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2605_12985.Setup

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Boundary Reduction and Local Extrema Characterization

This module establishes harmonicity of $\ln \varphi$ away from the triangle vertices, interior
non-extremality, existence of a global maximum on the boundary, vertex extremality, and the full
2D-to-1D reduction of local extrema along the boundary of a triangle for
Tommy Murphy and Kevin Tran, *An optimization problem for triangles* (`arXiv:2605.12985`).

## Main declarations

* `planeToComplex`: linear isometry equivalence identifying `Plane` with $\mathbb{C}$.
* `harmonicAt_log_dist`, `harmonicOnNhd_log_triDistProd`,
  `harmonicOnNhd_log_triDistProd_interior`: harmonicity of $\ln \varphi$ away from the vertices
  and on the open triangle interior.
* `not_isLocalMaxOn_triDistProd_interior`, `not_isLocalMinOn_triDistProd_interior`: absence of
  interior local maxima and local minima.
* `isMinOn_triDistProd_vertex`, `isLocalMinOn_triDistProd_vertex`,
  `not_isLocalMaxOn_triDistProd_vertex`, `exists_mem_frontier_isMaxOn_triDistProd`: vertex and
  boundary extremality results.
* `coordPhiSq_sub_coordPhiSq_zero`, `coordPhi_lt_coordPhi_zero_eventually`,
  `not_isLocalMinOn_triDistProd_triangleOpenSide`: inward normal decrease along open edges and
  absence of 2D local minima on open sides.
* `isLocalMinOn_triDistProd_triangleHull_iff`, `isLocalMaxOn_triDistProd_triangleHull_iff_openSide`,
  `isLocalMaxOn_triDistProd_frontier_iff_openSide`,
  `isLocalMinOn_triDistProd_frontier_iff_openSide`,
  `isLocalMaxOn_triDistProd_triangleHull_iff_frontier`: local extremum equivalences between the
  closed triangle, its boundary, and 1D adapted edge coordinates.
* `openSideLocalMaxSet`, `openSideLocalMinSet`, `localMinSet_triangleHull_eq`,
  `localMaxSet_triangleHull_eq`, `localMaxSet_frontier_eq`, `localMinSet_frontier_eq`: full
  characterizations of the 2D and boundary local extremum sets.

## Source correspondence

* Harmonicity of $\ln \varphi$, boundary attainment of the maximum, and vertex minima
  (`arXiv:2605.12985`, Section 2): `harmonicOnNhd_log_triDistProd_interior`,
  `not_isLocalMaxOn_triDistProd_interior`, `not_isLocalMinOn_triDistProd_interior`,
  `isMinOn_triDistProd_vertex`, `exists_mem_frontier_isMaxOn_triDistProd`.
* Reduction of boundary extrema to 1D adapted edge coordinates (`arXiv:2605.12985`, Sections 2
  and 4): `coordPhiSq_sub_coordPhiSq_zero`, `not_isLocalMinOn_triDistProd_triangleOpenSide`,
  `isLocalMinOn_triDistProd_triangleHull_iff`, `isLocalMaxOn_triDistProd_triangleHull_iff_frontier`,
  `localMaxSet_triangleHull_eq`, `localMinSet_frontier_eq`.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2605_12985

/-! ### Complex identification and harmonicity of $\ln \varphi$ -/

/-- Linear isometry equivalence from `Plane` to `ℂ`, sending `p ↦ p 0 + p 1 * Complex.I`. -/
@[expose] def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem planeToComplex_apply (p : Plane) :
    planeToComplex p = p 0 + p 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply p

private theorem norm_planeToComplex_sub (p q : Plane) :
    ‖planeToComplex p - planeToComplex q‖ = dist p q := by
  rw [← map_sub, planeToComplex.norm_map, dist_eq_norm]

private theorem harmonicAt_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {g : E₂ → ℝ} {x : E₁}
    (hg : InnerProductSpace.HarmonicAt g (e x)) :
    InnerProductSpace.HarmonicAt (g ∘ e) x := by
  refine ⟨hg.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_⟩
  have hΔ : ∀ y : E₁, Laplacian.laplacian (g ∘ e) y = Laplacian.laplacian g (e y) := by
    intro y
    let b := stdOrthonormalBasis ℝ E₁
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ e) b,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (b.map e)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomp := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g
      uniqueDiffOn_univ (Set.mem_univ (e y)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
    change iteratedFDeriv ℝ 2 (g ∘ e.toContinuousLinearEquiv) y ![b i, b i] =
      iteratedFDeriv ℝ 2 g (e y) ![(b.map e) i, (b.map e) i]
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; ext k; fin_cases k <;> simp [b]
  filter_upwards [e.continuous.continuousAt.tendsto.eventually hg.2] with y hy
  change Laplacian.laplacian (g ∘ e) y = 0
  rw [hΔ y]; exact hy

/-- `Real.log (dist · c)` is harmonic away from `c`. -/
theorem harmonicAt_log_dist (c : Plane) {p : Plane} (hp : p ≠ c) :
    InnerProductSpace.HarmonicAt (fun q : Plane => Real.log (dist q c)) p := by
  let f : ℂ → ℂ := fun z => z - planeToComplex c
  have hf : AnalyticAt ℂ f (planeToComplex p) := analyticAt_id.sub analyticAt_const
  have hne : f (planeToComplex p) ≠ 0 := sub_ne_zero.mpr (planeToComplex.injective.ne hp)
  have hharm : InnerProductSpace.HarmonicAt
      ((fun z => Real.log ‖f z‖) ∘ planeToComplex) p :=
    harmonicAt_comp_linearIsometryEquiv planeToComplex (hf.harmonicAt_log_norm hne)
  convert hharm using 1
  ext q; simp only [Function.comp_apply, f, norm_planeToComplex_sub]

/-- `Real.log (dist · c)` is harmonic in a neighborhood of `{c}ᶜ`. -/
theorem harmonicOnNhd_log_dist (c : Plane) :
    InnerProductSpace.HarmonicOnNhd (fun q : Plane => Real.log (dist q c)) {c}ᶜ :=
  fun _ hp => harmonicAt_log_dist c hp

/-- `Real.log (triDistProd t ·)` is harmonic away from the three vertices of `t`. -/
theorem harmonicOnNhd_log_triDistProd (t : Affine.Triangle ℝ Plane) :
    InnerProductSpace.HarmonicOnNhd (fun p => Real.log (triDistProd t p))
      (Set.range t.points)ᶜ := by
  intro p hp
  have hp0 : p ≠ t.points 0 := fun h => hp ⟨0, h.symm⟩
  have hp1 : p ≠ t.points 1 := fun h => hp ⟨1, h.symm⟩
  have hp2 : p ≠ t.points 2 := fun h => hp ⟨2, h.symm⟩
  have h0 := harmonicAt_log_dist (t.points 0) hp0
  have h1 := harmonicAt_log_dist (t.points 1) hp1
  have h2 := harmonicAt_log_dist (t.points 2) hp2
  have hev : (fun q => Real.log (triDistProd t q)) =ᶠ[𝓝 p]
      ((fun q => Real.log (dist q (t.points 0))) +
        (fun q => Real.log (dist q (t.points 1))) +
        (fun q => Real.log (dist q (t.points 2)))) := by
    have hn0 : ∀ᶠ q in 𝓝 p, q ≠ t.points 0 := continuousAt_id.eventually_ne hp0
    have hn1 : ∀ᶠ q in 𝓝 p, q ≠ t.points 1 := continuousAt_id.eventually_ne hp1
    have hn2 : ∀ᶠ q in 𝓝 p, q ≠ t.points 2 := continuousAt_id.eventually_ne hp2
    filter_upwards [hn0, hn1, hn2] with q hq0 hq1 hq2
    have hd0 : dist q (t.points 0) ≠ 0 := dist_ne_zero.mpr hq0
    have hd1 : dist q (t.points 1) ≠ 0 := dist_ne_zero.mpr hq1
    have hd2 : dist q (t.points 2) ≠ 0 := dist_ne_zero.mpr hq2
    have hmul01 : dist q (t.points 0) * dist q (t.points 1) ≠ 0 := mul_ne_zero hd0 hd1
    rw [triDistProd_def, Real.log_mul hmul01 hd2, Real.log_mul hd0 hd1]
    rfl
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr ((h0.add h1).add h2)

/-- `Real.log (triDistProd t ·)` is harmonic on the interior of `triangleHull t`. -/
theorem harmonicOnNhd_log_triDistProd_interior (t : Affine.Triangle ℝ Plane) :
    InnerProductSpace.HarmonicOnNhd (fun p => Real.log (triDistProd t p))
      (interior (triangleHull t)) :=
  (harmonicOnNhd_log_triDistProd t).mono
    (disjoint_interior_triangleHull_vertices t).subset_compl_right

/-! ### Interior non-extremality and vertex/boundary extrema -/

private def triComplexPolyFun (t : Affine.Triangle ℝ Plane) : ℂ → ℂ :=
  fun z => (z - planeToComplex (t.points 0)) * (z - planeToComplex (t.points 1)) *
    (z - planeToComplex (t.points 2))

private theorem triDistProd_eq_norm_triComplexPolyFun (t : Affine.Triangle ℝ Plane) (q : Plane) :
    triDistProd t q = ‖triComplexPolyFun t (planeToComplex q)‖ := by
  rw [triDistProd_def, triComplexPolyFun, norm_mul, norm_mul,
    norm_planeToComplex_sub, norm_planeToComplex_sub, norm_planeToComplex_sub]

private theorem not_eventually_eq_triComplexPolyFun (t : Affine.Triangle ℝ Plane) (z₀ : ℂ) :
    ¬∀ᶠ z in 𝓝 z₀, triComplexPolyFun t z = triComplexPolyFun t z₀ := by
  intro hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let a₀ := planeToComplex (t.points 0)
  let a₁ := planeToComplex (t.points 1)
  let a₂ := planeToComplex (t.points 2)
  let P : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C a₀) * (Polynomial.X - Polynomial.C a₁) *
      (Polynomial.X - Polynomial.C a₂)
  have hP_eval : ∀ z : ℂ, P.eval z = triComplexPolyFun t z := fun z => by
    simp [P, triComplexPolyFun, a₀, a₁, a₂]
  let seq : ℕ → ℂ := fun n => z₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have h1 : ((r / ((m : ℝ) + 2) : ℝ) : ℂ) = ((r / ((n : ℝ) + 2) : ℝ) : ℂ) :=
      add_left_cancel hmn
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_inj.mp h1
    have h3 : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp h2
    exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hr.ne' h3).symm)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.ball z₀ r := fun n => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
    exact div_lt_self hr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hinf : Set.Infinite
      {z : ℂ | P.eval z = (Polynomial.C (triComplexPolyFun t z₀)).eval z} :=
    (Set.infinite_range_of_injective hseq_inj).mono fun z hz => by
      obtain ⟨n, rfl⟩ := hz
      rw [Set.mem_ofPred_eq, hP_eval, Polynomial.eval_C]
      exact hball (hseq_mem n)
  have hEq := P.eq_of_infinite_eval_eq (Polynomial.C (triComplexPolyFun t z₀)) hinf
  have hdeg0 : P.natDegree = 0 := by rw [hEq, Polynomial.natDegree_C]
  have hm0 : (Polynomial.X - Polynomial.C a₀).Monic := Polynomial.monic_X_sub_C a₀
  have hm1 : (Polynomial.X - Polynomial.C a₁).Monic := Polynomial.monic_X_sub_C a₁
  have hm2 : (Polynomial.X - Polynomial.C a₂).Monic := Polynomial.monic_X_sub_C a₂
  have hdeg3 : P.natDegree = 3 := by
    dsimp [P]
    rw [(hm0.mul hm1).natDegree_mul hm2, hm0.natDegree_mul hm1,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  omega

private theorem differentiableAt_triComplexPolyFun (t : Affine.Triangle ℝ Plane) (z : ℂ) :
    DifferentiableAt ℂ (triComplexPolyFun t) z := by
  unfold triComplexPolyFun
  fun_prop

/-- `triDistProd t` has no local maximum on `triangleHull t` at any interior point. -/
theorem not_isLocalMaxOn_triDistProd_interior (t : Affine.Triangle ℝ Plane) {p : Plane}
    (hp : p ∈ interior (triangleHull t)) :
    ¬IsLocalMaxOn (triDistProd t) (triangleHull t) p := by
  intro hmax
  have hmax_loc : IsLocalMax (triDistProd t) p :=
    hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hp)
  have hmax_c : IsLocalMax (norm ∘ triComplexPolyFun t) (planeToComplex p) := by
    have hcont : Filter.Tendsto planeToComplex.symm (𝓝 (planeToComplex p)) (𝓝 p) := by
      have h : Filter.Tendsto planeToComplex.symm
          (𝓝 (planeToComplex p)) (𝓝 (planeToComplex.symm (planeToComplex p))) :=
        planeToComplex.symm.continuous.continuousAt
      rwa [planeToComplex.symm_apply_apply] at h
    refine (hcont.eventually hmax_loc).mono fun z hz => ?_
    change ‖triComplexPolyFun t z‖ ≤ ‖triComplexPolyFun t (planeToComplex p)‖
    rw [← triDistProd_eq_norm_triComplexPolyFun t p]
    have hzx : planeToComplex (planeToComplex.symm z) = z := planeToComplex.apply_symm_apply z
    rwa [← hzx, ← triDistProd_eq_norm_triComplexPolyFun t (planeToComplex.symm z)]
  have hd : ∀ᶠ z in 𝓝 (planeToComplex p), DifferentiableAt ℂ (triComplexPolyFun t) z :=
    Filter.Eventually.of_forall (differentiableAt_triComplexPolyFun t)
  exact not_eventually_eq_triComplexPolyFun t (planeToComplex p)
    (Complex.eventually_eq_of_isLocalMax_norm hd hmax_c)

/-- `triDistProd t` has no local minimum on `triangleHull t` at any interior point. -/
theorem not_isLocalMinOn_triDistProd_interior (t : Affine.Triangle ℝ Plane) {p : Plane}
    (hp : p ∈ interior (triangleHull t)) :
    ¬IsLocalMinOn (triDistProd t) (triangleHull t) p := by
  intro hmin
  have hmin_loc : IsLocalMin (triDistProd t) p :=
    hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hp)
  have hmin_c : IsLocalMin (norm ∘ triComplexPolyFun t) (planeToComplex p) := by
    have hcont : Filter.Tendsto planeToComplex.symm (𝓝 (planeToComplex p)) (𝓝 p) := by
      have h : Filter.Tendsto planeToComplex.symm
          (𝓝 (planeToComplex p)) (𝓝 (planeToComplex.symm (planeToComplex p))) :=
        planeToComplex.symm.continuous.continuousAt
      rwa [planeToComplex.symm_apply_apply] at h
    refine (hcont.eventually hmin_loc).mono fun z hz => ?_
    change ‖triComplexPolyFun t (planeToComplex p)‖ ≤ ‖triComplexPolyFun t z‖
    rw [← triDistProd_eq_norm_triComplexPolyFun t p]
    have hzx : planeToComplex (planeToComplex.symm z) = z := planeToComplex.apply_symm_apply z
    rwa [← hzx, ← triDistProd_eq_norm_triComplexPolyFun t (planeToComplex.symm z)]
  have hd : ∀ᶠ z in 𝓝 (planeToComplex p), DifferentiableAt ℂ (triComplexPolyFun t) z :=
    Filter.Eventually.of_forall (differentiableAt_triComplexPolyFun t)
  rcases Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hd hmin_c with hev | h0
  · exact not_eventually_eq_triComplexPolyFun t (planeToComplex p) hev
  · have hp0 : triDistProd t p = 0 := by
      rw [triDistProd_eq_norm_triComplexPolyFun, h0, norm_zero]
    rw [triDistProd_eq_zero_iff] at hp0
    have hmem : p ∈ Set.range t.points := by
      rcases hp0 with rfl | rfl | rfl <;> exact Set.mem_range_self _
    exact (disjoint_interior_triangleHull_vertices t).notMem_of_mem_left hp hmem

/-- `triDistProd t` achieves its global minimum on `triangleHull t` at each vertex. -/
theorem isMinOn_triDistProd_vertex (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    IsMinOn (triDistProd t) (triangleHull t) (t.points i) := by
  intro q _
  rw [Set.mem_ofPred_eq, triDistProd_vertex]
  exact triDistProd_nonneg t q

/-- Each vertex of `t` is a local minimum of `triDistProd t` on `triangleHull t`. -/
theorem isLocalMinOn_triDistProd_vertex (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    IsLocalMinOn (triDistProd t) (triangleHull t) (t.points i) :=
  (isMinOn_triDistProd_vertex t i).isLocalMinOn

/-- Each vertex of `t` is a local minimum of `triDistProd t` on `frontier (triangleHull t)`. -/
theorem isLocalMinOn_triDistProd_frontier_vertex (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) (t.points i) :=
  (isLocalMinOn_triDistProd_vertex t i).mono (isClosed_triangleHull t).frontier_subset

/-- No vertex of `t` is a local maximum of `triDistProd t` on `frontier (triangleHull t)`. -/
theorem not_isLocalMaxOn_triDistProd_frontier_vertex (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    ¬IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) (t.points i) := by
  intro hmax
  obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := by fin_cases i <;> decide
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  set d : ℝ := dist (t.points i) (t.points j)
  have hd : 0 < d := dist_pos.mpr (t.independent.injective.ne hij)
  set s : ℝ := min (1 / 2) (r / (2 * d))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hr (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs_le : s ≤ r / (2 * d) := min_le_right _ _
  let q : Plane := AffineMap.lineMap (t.points i) (t.points j) s
  have hq_open : q ∈ triangleOpenSide t i j :=
    lineMap_mem_triangleOpenSide t i j ⟨hs0, hs1⟩
  have hq_fr : q ∈ frontier (triangleHull t) :=
    triangleOpenSide_subset_frontier t i j hq_open
  have hq_ball : q ∈ Metric.ball (t.points i) r := by
    rw [Metric.mem_ball, dist_comm]
    have hdist : dist q (t.points i) = s * d := by
      dsimp only [q]
      rw [AffineMap.lineMap_apply, dist_eq_norm_vsub Plane, vadd_vsub, norm_smul,
        Real.norm_eq_abs, ← dist_eq_norm_vsub Plane, dist_comm, abs_of_pos hs0]
    rw [dist_comm, hdist]
    calc
      s * d ≤ (r / (2 * d)) * d := mul_le_mul_of_nonneg_right hs_le hd.le
      _ = r / 2 := by field_simp [hd.ne']
      _ < r := half_lt_self hr
  have hle : triDistProd t q ≤ triDistProd t (t.points i) := hball ⟨hq_ball, hq_fr⟩
  rw [triDistProd_vertex] at hle
  have hpos : 0 < triDistProd t q := by
    rw [triDistProd_pos_iff]
    have hdisj := triangleOpenSide_disjoint_vertices t hij
    exact ⟨fun h => hdisj.notMem_of_mem_left hq_open ⟨0, h.symm⟩,
      fun h => hdisj.notMem_of_mem_left hq_open ⟨1, h.symm⟩,
      fun h => hdisj.notMem_of_mem_left hq_open ⟨2, h.symm⟩⟩
  exact hle.not_gt hpos

/-- No vertex of `t` is a local maximum of `triDistProd t` on `triangleHull t`. -/
theorem not_isLocalMaxOn_triDistProd_vertex (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    ¬IsLocalMaxOn (triDistProd t) (triangleHull t) (t.points i) :=
  fun h => not_isLocalMaxOn_triDistProd_frontier_vertex t i
    (h.mono (isClosed_triangleHull t).frontier_subset)

/-- `triDistProd t` attains its global maximum on `triangleHull t` at a boundary point. -/
theorem exists_mem_frontier_isMaxOn_triDistProd (t : Affine.Triangle ℝ Plane) :
    ∃ p ∈ frontier (triangleHull t), IsMaxOn (triDistProd t) (triangleHull t) p := by
  obtain ⟨p, hp_hull, hp_max⟩ := (isCompact_triangleHull t).exists_isMaxOn
    (nonempty_triangleHull t) (continuous_triDistProd t).continuousOn
  have hp_cl : p ∈ closure (triangleHull t) := subset_closure hp_hull
  rw [closure_eq_interior_union_frontier, Set.mem_union] at hp_cl
  rcases hp_cl with hp_int | hp_fr
  · exact absurd hp_max.isLocalMaxOn (not_isLocalMaxOn_triDistProd_interior t hp_int)
  · exact ⟨p, hp_fr, hp_max⟩

/-! ### Inward normal decrease and 2D-vs-1D boundary reduction -/

/-- Exact algebraic difference between `coordPhiSq a b x y` and `coordPhiSq a b x 0`. -/
theorem coordPhiSq_sub_coordPhiSq_zero (a b x y : ℝ) :
    coordPhiSq a b x y - coordPhiSq a b x 0 =
      y * (-2 * b * x ^ 2 * (1 - x) ^ 2 +
        y * (x ^ 2 * (1 - x) ^ 2 +
          (x ^ 2 + (x - 1) ^ 2 + y ^ 2) * ((x - a) ^ 2 + (y - b) ^ 2))) := by
  rw [coordPhiSq_def, coordPhiSq_def]
  ring

private theorem coordPhi_inward_factor_eventually_neg (a : ℝ) {b : ℝ} (hb : 0 < b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x y : ℝ, |x - x₀| < δ → |y| < δ →
      -2 * b * x ^ 2 * (1 - x) ^ 2 +
        y * (x ^ 2 * (1 - x) ^ 2 +
          (x ^ 2 + (x - 1) ^ 2 + y ^ 2) * ((x - a) ^ 2 + (y - b) ^ 2)) < 0 := by
  let P : ℝ × ℝ → ℝ := fun q =>
    -2 * b * q.1 ^ 2 * (1 - q.1) ^ 2 +
      q.2 * (q.1 ^ 2 * (1 - q.1) ^ 2 +
        (q.1 ^ 2 + (q.1 - 1) ^ 2 + q.2 ^ 2) * ((q.1 - a) ^ 2 + (q.2 - b) ^ 2))
  have hcont : Continuous P := by fun_prop
  have hneg : P (x₀, 0) < 0 := by
    simp only [P, zero_mul, add_zero]
    have hx0 : 0 < x₀ := hx₀.1
    have h1x : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
    have hpos : 0 < b * x₀ ^ 2 * (1 - x₀) ^ 2 :=
      mul_pos (mul_pos hb (sq_pos_of_pos hx0)) (sq_pos_of_pos h1x)
    linarith
  have hev : ∀ᶠ q in 𝓝 (x₀, 0), P q < 0 := hcont.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  exact hball (a := (x, y)) <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hx, hy⟩

/-- Moving inward (`y > 0`) near an open-edge point strictly decreases `coordPhi`. -/
theorem coordPhi_lt_coordPhi_zero_eventually (a : ℝ) {b : ℝ} (hb : 0 < b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x y : ℝ, |x - x₀| < δ → 0 < y → y < δ →
      coordPhi a b x y < coordPhi a b x 0 := by
  obtain ⟨δ, hδ, hP⟩ := coordPhi_inward_factor_eventually_neg a hb hx₀
  refine ⟨δ, hδ, fun x y hx hy0 hyδ => ?_⟩
  have hfac := hP x y hx (by rwa [abs_of_pos hy0])
  have hsq : coordPhiSq a b x y < coordPhiSq a b x 0 := by
    rw [← sub_neg, coordPhiSq_sub_coordPhiSq_zero]
    exact mul_neg_of_pos_of_neg hy0 hfac
  rw [coordPhi_def, coordPhi_def]
  exact Real.sqrt_lt_sqrt (coordPhiSq_nonneg a b x y) hsq

/-- Moving non-strictly inward (`y ≥ 0`) near an open-edge point does not increase `coordPhi`. -/
theorem coordPhi_le_coordPhi_zero_eventually (a : ℝ) {b : ℝ} (hb : 0 < b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x y : ℝ, |x - x₀| < δ → 0 ≤ y → y < δ →
      coordPhi a b x y ≤ coordPhi a b x 0 := by
  obtain ⟨δ, hδ, hlt⟩ := coordPhi_lt_coordPhi_zero_eventually a hb hx₀
  refine ⟨δ, hδ, fun x y hx hy0 hyδ => ?_⟩
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · exact le_rfl
  · exact (hlt x y hx hypos hyδ).le

private theorem exists_third_vertex {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- No open-edge point of `t` is a 2D local minimum of `triDistProd t` on `triangleHull t`. -/
theorem not_isLocalMinOn_triDistProd_triangleOpenSide (t : Affine.Triangle ℝ Plane)
    {i j : Fin 3} (hij : i ≠ j) {p : Plane} (hp : p ∈ triangleOpenSide t i j) :
    ¬IsLocalMinOn (triDistProd t) (triangleHull t) p := by
  obtain ⟨k, hik, hjk⟩ := exists_third_vertex hij
  set E := adaptedEquiv t hij hik hjk
  set a := adaptedA t hij hik hjk
  set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  obtain ⟨q, hqp⟩ := E.surjective p
  rw [← hqp, adaptedEquiv_mem_triangleOpenSide_iff t hij hik hjk] at hp
  rcases hp with ⟨hq2, hx₀⟩
  have hq : q = (q.1, 0) := Prod.ext rfl hq2
  rw [hq] at hqp
  rw [← hqp, isLocalMinOn_triDistProd_iff_coordPhi t hij hik hjk (triangleHull t) (q.1, 0)]
  intro hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmin
  obtain ⟨δ, hδ, hlt⟩ := coordPhi_lt_coordPhi_zero_eventually a hb hx₀
  set y : ℝ := min (ε / 2) (min (δ / 2)
    (min (b * q.1 / (2 * (|a| + 1))) (b * (1 - q.1) / (2 * (|1 - a| + 1)))))
  have hy0 : 0 < y := lt_min (half_pos hε) (lt_min (half_pos hδ) (lt_min
    (div_pos (mul_pos hb hx₀.1) (by positivity))
    (div_pos (mul_pos hb (sub_pos.mpr hx₀.2)) (by positivity))))
  have hyε : y < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hyδ : y < δ := lt_of_le_of_lt (min_le_right _ _ |>.trans (min_le_left _ _)) (half_lt_self hδ)
  have hy_hull : (q.1, y) ∈ E ⁻¹' triangleHull t := by
    rw [adaptedEquiv_preimage_triangleHull]
    refine ⟨hy0.le, ?_, ?_⟩
    · have hy1 : y ≤ b * q.1 / (2 * (|a| + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have ha1 : 0 < |a| + 1 := by positivity
      calc
        a * y ≤ |a| * y := mul_le_mul_of_nonneg_right (le_abs_self a) hy0.le
        _ ≤ (|a| + 1) * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
        _ ≤ (|a| + 1) * (b * q.1 / (2 * (|a| + 1))) :=
          mul_le_mul_of_nonneg_left hy1 ha1.le
        _ = b * q.1 / 2 := by field_simp [ha1.ne']
        _ ≤ b * q.1 := half_le_self (mul_pos hb hx₀.1).le
    · have hy2 : y ≤ b * (1 - q.1) / (2 * (|1 - a| + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have ha2 : 0 < |1 - a| + 1 := by positivity
      calc
        (1 - a) * y ≤ |1 - a| * y := mul_le_mul_of_nonneg_right (le_abs_self (1 - a)) hy0.le
        _ ≤ (|1 - a| + 1) * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
        _ ≤ (|1 - a| + 1) * (b * (1 - q.1) / (2 * (|1 - a| + 1))) :=
          mul_le_mul_of_nonneg_left hy2 ha2.le
        _ = b * (1 - q.1) / 2 := by field_simp [ha2.ne']
        _ ≤ b * (1 - q.1) := half_le_self (mul_pos hb (sub_pos.mpr hx₀.2)).le
  have hy_ball : (q.1, y) ∈ Metric.ball (q.1, 0) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      sub_zero, abs_of_pos hy0]
    exact ⟨hε, hyε⟩
  have hle : coordPhi a b q.1 0 ≤ coordPhi a b q.1 y := hball ⟨hy_ball, hy_hull⟩
  have hlt' : coordPhi a b q.1 y < coordPhi a b q.1 0 :=
    hlt q.1 y (by simpa using hδ) hy0 hyδ
  exact hle.not_gt hlt'

private theorem mem_triangleSide_iff_vertices_or_openSide (t : Affine.Triangle ℝ Plane)
    {i j : Fin 3} (hij : i ≠ j) (p : Plane) :
    p ∈ triangleSide t i j ↔ p = t.points i ∨ p = t.points j ∨ p ∈ triangleOpenSide t i j := by
  obtain ⟨k, hik, hjk⟩ := exists_third_vertex hij
  obtain ⟨⟨x, y⟩, rfl⟩ := (adaptedEquiv t hij hik hjk).surjective p
  rw [adaptedEquiv_mem_triangleSide_iff, adaptedEquiv_mem_triangleOpenSide_iff]
  constructor
  · rintro ⟨rfl, hx0, hx1⟩
    rcases eq_or_lt_of_le hx0 with rfl | h0
    · exact Or.inl (adaptedEquiv_zero_zero t hij hik hjk)
    · rcases eq_or_lt_of_le hx1 with rfl | h1
      · exact Or.inr (Or.inl (adaptedEquiv_one_zero t hij hik hjk))
      · exact Or.inr (Or.inr ⟨rfl, h0, h1⟩)
  · rintro (h | h | ⟨rfl, hx⟩)
    · have hxy := (adaptedEquiv t hij hik hjk).injective
        (h.trans (adaptedEquiv_zero_zero t hij hik hjk).symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨rfl, by norm_num, by norm_num⟩
    · have hxy := (adaptedEquiv t hij hik hjk).injective
        (h.trans (adaptedEquiv_one_zero t hij hik hjk).symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨rfl, by norm_num, by norm_num⟩
    · exact ⟨rfl, hx.1.le, hx.2.le⟩

/-- The boundary `frontier (triangleHull t)` decomposes into the three vertices and the three open
edges. -/
theorem frontier_triangleHull_eq_vertices_union_openSides (t : Affine.Triangle ℝ Plane) :
    frontier (triangleHull t) = Set.range t.points ∪
      triangleOpenSide t 0 1 ∪ triangleOpenSide t 1 2 ∪ triangleOpenSide t 2 0 := by
  ext p
  rw [mem_frontier_triangleHull_iff, Set.mem_union, Set.mem_union, Set.mem_union]
  rw [mem_triangleSide_iff_vertices_or_openSide t (by decide : (0 : Fin 3) ≠ 1),
    mem_triangleSide_iff_vertices_or_openSide t (by decide : (1 : Fin 3) ≠ 2),
    mem_triangleSide_iff_vertices_or_openSide t (by decide : (2 : Fin 3) ≠ 0)]
  constructor
  · rintro (h | h | h)
    · rcases h with rfl | rfl | ho
      · left; left; left; exact Set.mem_range_self 0
      · left; left; left; exact Set.mem_range_self 1
      · left; left; right; exact ho
    · rcases h with rfl | rfl | ho
      · left; left; left; exact Set.mem_range_self 1
      · left; left; left; exact Set.mem_range_self 2
      · left; right; exact ho
    · rcases h with rfl | rfl | ho
      · left; left; left; exact Set.mem_range_self 2
      · left; left; left; exact Set.mem_range_self 0
      · right; exact ho
  · rintro (((⟨m, rfl⟩ | ho) | ho) | ho)
    · fin_cases m
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr ho))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ho)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ho)))

/-- A point `p ∈ triangleHull t` is a 2D local minimum of `triDistProd t` on `triangleHull t` if
and only if `p` is one of the three vertices of `t`. -/
theorem isLocalMinOn_triDistProd_triangleHull_iff (t : Affine.Triangle ℝ Plane) {p : Plane}
    (hp : p ∈ triangleHull t) :
    IsLocalMinOn (triDistProd t) (triangleHull t) p ↔ p ∈ Set.range t.points := by
  constructor
  · intro hmin
    have hp_cl : p ∈ closure (triangleHull t) := subset_closure hp
    rw [closure_eq_interior_union_frontier, Set.mem_union] at hp_cl
    rcases hp_cl with hp_int | hp_fr
    · exact absurd hmin (not_isLocalMinOn_triDistProd_interior t hp_int)
    · rw [frontier_triangleHull_eq_vertices_union_openSides] at hp_fr
      rcases hp_fr with ((hv | h01) | h12) | h20
      · exact hv
      · exact absurd hmin
          (not_isLocalMinOn_triDistProd_triangleOpenSide t (by decide : (0 : Fin 3) ≠ 1) h01)
      · exact absurd hmin
          (not_isLocalMinOn_triDistProd_triangleOpenSide t (by decide : (1 : Fin 3) ≠ 2) h12)
      · exact absurd hmin
          (not_isLocalMinOn_triDistProd_triangleOpenSide t (by decide : (2 : Fin 3) ≠ 0) h20)
  · rintro ⟨i, rfl⟩
    exact isLocalMinOn_triDistProd_vertex t i

private theorem tendsto_mk_zero_nhdsWithin_triangleHull (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x₀ : ℝ) :
    Filter.Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝[Set.Ioo 0 1] x₀)
      (𝓝[(adaptedEquiv t hij hik hjk) ⁻¹' triangleHull t] (x₀, 0)) := by
  refine (Continuous.continuousWithinAt (by fun_prop) |>.tendsto_nhdsWithin_image).mono_right ?_
  refine nhdsWithin_mono _ ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [adaptedEquiv_preimage_triangleHull, Set.mem_ofPred_eq]
  have hb := adaptedB_pos t hij hik hjk
  exact ⟨le_rfl, by simpa using mul_nonneg hb.le hx.1.le,
    by simpa using mul_nonneg hb.le (sub_nonneg.mpr hx.2.le)⟩

private theorem tendsto_mk_zero_nhdsWithin_frontier (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x₀ : ℝ) :
    Filter.Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝[Set.Ioo 0 1] x₀)
      (𝓝[(adaptedEquiv t hij hik hjk) ⁻¹' frontier (triangleHull t)] (x₀, 0)) := by
  refine (Continuous.continuousWithinAt (by fun_prop) |>.tendsto_nhdsWithin_image).mono_right ?_
  refine nhdsWithin_mono _ ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_preimage, adaptedEquiv_mem_frontier_triangleHull_iff]
  have hb := adaptedB_pos t hij hik hjk
  exact ⟨⟨le_rfl, by simpa using mul_nonneg hb.le hx.1.le,
    by simpa using mul_nonneg hb.le (sub_nonneg.mpr hx.2.le)⟩, Or.inl rfl⟩

/-- Along any open edge, 2D local maximality on `triangleHull t` is equivalent to 1D local
maximality in adapted edge coordinates. -/
theorem isLocalMaxOn_triDistProd_triangleHull_iff_openSide (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMaxOn (triDistProd t) (triangleHull t) (adaptedEquiv t hij hik hjk (x₀, 0)) ↔
      IsLocalMaxOn (fun x => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) x 0)
        (Set.Ioo 0 1) x₀ := by
  set a := adaptedA t hij hik hjk
  set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  rw [isLocalMaxOn_triDistProd_iff_coordPhi t hij hik hjk (triangleHull t) (x₀, 0)]
  constructor
  · intro hmax
    exact (tendsto_mk_zero_nhdsWithin_triangleHull t hij hik hjk x₀).eventually hmax
  · intro hmax1d
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hmax1d
    obtain ⟨δ, hδ, hle⟩ := coordPhi_le_coordPhi_zero_eventually a hb hx₀
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx₀)
    set r : ℝ := min ε₁ (min δ ε₂)
    have hr : 0 < r := lt_min hε₁ (lt_min hδ hε₂)
    refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩
    rintro ⟨x, y⟩ ⟨hball, hhull⟩
    rw [adaptedEquiv_preimage_triangleHull, Set.mem_ofPred_eq] at hhull
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hball
    have hx_dist : |x - x₀| < δ :=
      lt_of_lt_of_le hball.1 (min_le_right _ _ |>.trans (min_le_left _ _))
    have hy_nonneg : 0 ≤ y := hhull.1
    have hy_lt : y < δ := by
      have hy_abs : |y| < δ :=
        lt_of_lt_of_le hball.2 (min_le_right _ _ |>.trans (min_le_left _ _))
      rwa [abs_of_nonneg hy_nonneg] at hy_abs
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine hball₂ ?_
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hball.1 (min_le_right _ _ |>.trans (min_le_right _ _))
    have hx_ball1 : x ∈ Metric.ball x₀ ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hball.1 (min_le_left _ _)
    exact (hle x y hx_dist hy_nonneg hy_lt).trans (hball₁ ⟨hx_ball1, hx_Ioo⟩)

/-- Along any open edge, boundary local maximality on `frontier (triangleHull t)` is equivalent to
1D local maximality in adapted edge coordinates. -/
theorem isLocalMaxOn_triDistProd_frontier_iff_openSide (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMaxOn (triDistProd t) (frontier (triangleHull t))
        (adaptedEquiv t hij hik hjk (x₀, 0)) ↔
      IsLocalMaxOn (fun x => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) x 0)
        (Set.Ioo 0 1) x₀ := by
  constructor
  · intro hmax
    rw [isLocalMaxOn_triDistProd_iff_coordPhi t hij hik hjk (frontier (triangleHull t)) (x₀, 0)]
      at hmax
    exact (tendsto_mk_zero_nhdsWithin_frontier t hij hik hjk x₀).eventually hmax
  · intro hmax1d
    exact ((isLocalMaxOn_triDistProd_triangleHull_iff_openSide t hij hik hjk hx₀).mpr hmax1d).mono
      (isClosed_triangleHull t).frontier_subset

/-- Along any open edge, boundary local minimality on `frontier (triangleHull t)` is equivalent to
1D local minimality in adapted edge coordinates. -/
theorem isLocalMinOn_triDistProd_frontier_iff_openSide (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMinOn (triDistProd t) (frontier (triangleHull t))
        (adaptedEquiv t hij hik hjk (x₀, 0)) ↔
      IsLocalMinOn (fun x => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) x 0)
        (Set.Ioo 0 1) x₀ := by
  set a := adaptedA t hij hik hjk
  set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  rw [isLocalMinOn_triDistProd_iff_coordPhi t hij hik hjk (frontier (triangleHull t)) (x₀, 0)]
  constructor
  · intro hmin
    exact (tendsto_mk_zero_nhdsWithin_frontier t hij hik hjk x₀).eventually hmin
  · intro hmin1d
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hmin1d
    let U₀ : Set (ℝ × ℝ) :=
      {q | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ a * q.2 < b * q.1 ∧ (1 - a) * q.2 < b * (1 - q.1)}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_lt (continuous_const.mul continuous_snd)
            (continuous_const.mul continuous_fst)).inter
          (isOpen_lt (continuous_const.mul continuous_snd)
            (continuous_const.mul (continuous_const.sub continuous_fst))))
    have hU₀_mem : (x₀, 0) ∈ U₀ :=
      ⟨hx₀, by simpa using mul_pos hb hx₀.1, by simpa using mul_pos hb (sub_pos.mpr hx₀.2)⟩
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hU₀_open.mem_nhds hU₀_mem)
    set r : ℝ := min ε₁ ε₂
    have hr : 0 < r := lt_min hε₁ hε₂
    refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩
    rintro ⟨x, y⟩ ⟨hball, hfr⟩
    rw [Set.mem_preimage, adaptedEquiv_mem_frontier_triangleHull_iff] at hfr
    have hq_U₀ : (x, y) ∈ U₀ := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hball)
    have hy0 : y = 0 := by
      rcases hfr.2 with rfl | h1 | h2
      · rfl
      · exact absurd h1 hq_U₀.2.1.ne
      · exact absurd h2 hq_U₀.2.2.ne
    subst hy0
    have hx_ball1 : x ∈ Metric.ball x₀ ε₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
      exact lt_of_lt_of_le hball.1 (min_le_left _ _)
    exact hball₁ ⟨hx_ball1, hq_U₀.1⟩

private theorem isLocalMaxOn_triDistProd_triangleHull_of_openSide (t : Affine.Triangle ℝ Plane)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : Plane}
    (hp : p ∈ triangleOpenSide t i j)
    (hfr : IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p) :
    IsLocalMaxOn (triDistProd t) (triangleHull t) p := by
  obtain ⟨⟨x, y⟩, hxy⟩ := (adaptedEquiv t hij hik hjk).surjective p
  rw [← hxy, adaptedEquiv_mem_triangleOpenSide_iff] at hp
  have hp' : adaptedEquiv t hij hik hjk (x, 0) = p := by rwa [← hp.1]
  rw [← hp'] at hfr ⊢
  exact (isLocalMaxOn_triDistProd_triangleHull_iff_openSide t hij hik hjk hp.2).mpr
    ((isLocalMaxOn_triDistProd_frontier_iff_openSide t hij hik hjk hp.2).mp hfr)

/-- For any boundary point `p ∈ frontier (triangleHull t)`, 2D local maximality on
`triangleHull t` is equivalent to boundary local maximality on `frontier (triangleHull t)`. -/
theorem isLocalMaxOn_triDistProd_triangleHull_iff_frontier (t : Affine.Triangle ℝ Plane)
    {p : Plane} (hp : p ∈ frontier (triangleHull t)) :
    IsLocalMaxOn (triDistProd t) (triangleHull t) p ↔
      IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p := by
  constructor
  · intro h; exact h.mono (isClosed_triangleHull t).frontier_subset
  · intro hfr
    rw [frontier_triangleHull_eq_vertices_union_openSides] at hp
    rcases hp with ((⟨m, rfl⟩ | h01) | h12) | h20
    · exact absurd hfr (not_isLocalMaxOn_triDistProd_frontier_vertex t m)
    · exact isLocalMaxOn_triDistProd_triangleHull_of_openSide t
        0 1 2 (by decide) (by decide) (by decide) h01 hfr
    · exact isLocalMaxOn_triDistProd_triangleHull_of_openSide t
        1 2 0 (by decide) (by decide) (by decide) h12 hfr
    · exact isLocalMaxOn_triDistProd_triangleHull_of_openSide t
        2 0 1 (by decide) (by decide) (by decide) h20 hfr

/-- Equivalence of local maxima on `triangleHull t` and on `frontier (triangleHull t)` for
arbitrary points `p : Plane` when domain membership is included. -/
theorem mem_triangleHull_and_isLocalMaxOn_iff_frontier (t : Affine.Triangle ℝ Plane) (p : Plane) :
    (p ∈ triangleHull t ∧ IsLocalMaxOn (triDistProd t) (triangleHull t) p) ↔
      (p ∈ frontier (triangleHull t) ∧
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p) := by
  constructor
  · rintro ⟨hp_hull, hmax⟩
    have hp_cl : p ∈ closure (triangleHull t) := subset_closure hp_hull
    rw [closure_eq_interior_union_frontier, Set.mem_union] at hp_cl
    rcases hp_cl with hp_int | hp_fr
    · exact absurd hmax (not_isLocalMaxOn_triDistProd_interior t hp_int)
    · exact ⟨hp_fr, (isLocalMaxOn_triDistProd_triangleHull_iff_frontier t hp_fr).mp hmax⟩
  · rintro ⟨hp_fr, hmax⟩
    exact ⟨(isClosed_triangleHull t).frontier_subset hp_fr,
      (isLocalMaxOn_triDistProd_triangleHull_iff_frontier t hp_fr).mpr hmax⟩

/-! ### Full characterizations of 2D and boundary local extremum sets -/

/-- Image on `triangleOpenSide t i j` of the 1D local maxima of `coordPhi ... · 0` on `(0, 1)`. -/
@[expose] def openSideLocalMaxSet (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Set Plane :=
  (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      IsLocalMaxOn (fun u => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) u 0)
        (Set.Ioo 0 1) x}

/-- Image on `triangleOpenSide t i j` of the 1D local minima of `coordPhi ... · 0` on `(0, 1)`. -/
@[expose] def openSideLocalMinSet (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Set Plane :=
  (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      IsLocalMinOn (fun u => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) u 0)
        (Set.Ioo 0 1) x}

theorem openSideLocalMaxSet_def (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        {x ∈ Set.Ioo (0 : ℝ) 1 |
          IsLocalMaxOn (fun u => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) u 0)
            (Set.Ioo 0 1) x} := rfl

theorem openSideLocalMinSet_def (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMinSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        {x ∈ Set.Ioo (0 : ℝ) 1 |
          IsLocalMinOn (fun u => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) u 0)
            (Set.Ioo 0 1) x} := rfl

theorem adaptedEquiv_edge_injective (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) :=
  fun _ _ h => (Prod.mk.inj ((adaptedEquiv t hij hik hjk).injective h)).1

theorem openSideLocalMaxSet_eq_inter_triangleHull (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk =
      triangleOpenSide t i j ∩ {p | IsLocalMaxOn (triDistProd t) (triangleHull t) p} := by
  ext p
  rw [openSideLocalMaxSet_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨?_, (isLocalMaxOn_triDistProd_triangleHull_iff_openSide t hij hik hjk hx).mpr hmax⟩
    rw [adaptedEquiv_mem_triangleOpenSide_iff]
    exact ⟨rfl, hx⟩
  · rintro ⟨hp_open, hmax⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (adaptedEquiv t hij hik hjk).surjective p
    rw [adaptedEquiv_mem_triangleOpenSide_iff] at hp_open
    rcases hp_open with ⟨rfl, hx⟩
    exact ⟨x, ⟨hx, (isLocalMaxOn_triDistProd_triangleHull_iff_openSide t hij hik hjk hx).mp hmax⟩,
      rfl⟩

theorem openSideLocalMaxSet_eq_inter_frontier (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk =
      triangleOpenSide t i j ∩
        {p | IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p} := by
  ext p
  rw [openSideLocalMaxSet_eq_inter_triangleHull, Set.mem_inter_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  exact isLocalMaxOn_triDistProd_triangleHull_iff_frontier t
    (triangleOpenSide_subset_frontier t i j hp)

theorem openSideLocalMinSet_eq_inter_frontier (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMinSet t i j k hij hik hjk =
      triangleOpenSide t i j ∩
        {p | IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p} := by
  ext p
  rw [openSideLocalMinSet_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨?_, (isLocalMinOn_triDistProd_frontier_iff_openSide t hij hik hjk hx).mpr hmin⟩
    rw [adaptedEquiv_mem_triangleOpenSide_iff]
    exact ⟨rfl, hx⟩
  · rintro ⟨hp_open, hmin⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (adaptedEquiv t hij hik hjk).surjective p
    rw [adaptedEquiv_mem_triangleOpenSide_iff] at hp_open
    rcases hp_open with ⟨rfl, hx⟩
    exact ⟨x, ⟨hx, (isLocalMinOn_triDistProd_frontier_iff_openSide t hij hik hjk hx).mp hmin⟩,
      rfl⟩

theorem openSideLocalMaxSet_subset_triangleOpenSide (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk ⊆ triangleOpenSide t i j := by
  rw [openSideLocalMaxSet_eq_inter_triangleHull]
  exact Set.inter_subset_left

theorem openSideLocalMinSet_subset_triangleOpenSide (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMinSet t i j k hij hik hjk ⊆ triangleOpenSide t i j := by
  rw [openSideLocalMinSet_eq_inter_frontier]
  exact Set.inter_subset_left

theorem openSideLocalMaxSet_pairwise_disjoint (t : Affine.Triangle ℝ Plane) :
    Disjoint (openSideLocalMaxSet t 0 1 2 (by decide) (by decide) (by decide))
      (openSideLocalMaxSet t 1 2 0 (by decide) (by decide) (by decide)) ∧
    Disjoint (openSideLocalMaxSet t 1 2 0 (by decide) (by decide) (by decide))
      (openSideLocalMaxSet t 2 0 1 (by decide) (by decide) (by decide)) ∧
    Disjoint (openSideLocalMaxSet t 2 0 1 (by decide) (by decide) (by decide))
      (openSideLocalMaxSet t 0 1 2 (by decide) (by decide) (by decide)) :=
  let h := triangleOpenSide_pairwise_disjoint t
  ⟨h.1.mono (openSideLocalMaxSet_subset_triangleOpenSide t 0 1 2 _ _ _)
      (openSideLocalMaxSet_subset_triangleOpenSide t 1 2 0 _ _ _),
   h.2.1.mono (openSideLocalMaxSet_subset_triangleOpenSide t 1 2 0 _ _ _)
      (openSideLocalMaxSet_subset_triangleOpenSide t 2 0 1 _ _ _),
   h.2.2.mono (openSideLocalMaxSet_subset_triangleOpenSide t 2 0 1 _ _ _)
      (openSideLocalMaxSet_subset_triangleOpenSide t 0 1 2 _ _ _)⟩

theorem openSideLocalMinSet_pairwise_disjoint (t : Affine.Triangle ℝ Plane) :
    Disjoint (openSideLocalMinSet t 0 1 2 (by decide) (by decide) (by decide))
      (openSideLocalMinSet t 1 2 0 (by decide) (by decide) (by decide)) ∧
    Disjoint (openSideLocalMinSet t 1 2 0 (by decide) (by decide) (by decide))
      (openSideLocalMinSet t 2 0 1 (by decide) (by decide) (by decide)) ∧
    Disjoint (openSideLocalMinSet t 2 0 1 (by decide) (by decide) (by decide))
      (openSideLocalMinSet t 0 1 2 (by decide) (by decide) (by decide)) :=
  let h := triangleOpenSide_pairwise_disjoint t
  ⟨h.1.mono (openSideLocalMinSet_subset_triangleOpenSide t 0 1 2 _ _ _)
      (openSideLocalMinSet_subset_triangleOpenSide t 1 2 0 _ _ _),
   h.2.1.mono (openSideLocalMinSet_subset_triangleOpenSide t 1 2 0 _ _ _)
      (openSideLocalMinSet_subset_triangleOpenSide t 2 0 1 _ _ _),
   h.2.2.mono (openSideLocalMinSet_subset_triangleOpenSide t 2 0 1 _ _ _)
      (openSideLocalMinSet_subset_triangleOpenSide t 0 1 2 _ _ _)⟩

theorem openSideLocalMaxSet_disjoint_vertices (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (openSideLocalMaxSet t i j k hij hik hjk) (Set.range t.points) :=
  (triangleOpenSide_disjoint_vertices t hij).mono_left
    (openSideLocalMaxSet_subset_triangleOpenSide t i j k hij hik hjk)

theorem openSideLocalMinSet_disjoint_vertices (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (openSideLocalMinSet t i j k hij hik hjk) (Set.range t.points) :=
  (triangleOpenSide_disjoint_vertices t hij).mono_left
    (openSideLocalMinSet_subset_triangleOpenSide t i j k hij hik hjk)

/-- The set of 2D local minima of `triDistProd t` on `triangleHull t` is precisely the three
vertices `Set.range t.points`. -/
theorem localMinSet_triangleHull_eq (t : Affine.Triangle ℝ Plane) :
    {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p} =
      Set.range t.points := by
  ext p
  rw [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hmin⟩
    exact (isLocalMinOn_triDistProd_triangleHull_iff t hp).mp hmin
  · rintro ⟨i, rfl⟩
    exact ⟨points_mem_triangleHull t i, isLocalMinOn_triDistProd_vertex t i⟩

/-- The set of 2D local maxima of `triDistProd t` on `triangleHull t` equals the set of boundary
local maxima on `frontier (triangleHull t)`. -/
theorem localMaxSet_triangleHull_eq_frontier (t : Affine.Triangle ℝ Plane) :
    {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p} =
      {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p} := by
  ext p
  exact mem_triangleHull_and_isLocalMaxOn_iff_frontier t p

/-- The set of boundary local maxima of `triDistProd t` on `frontier (triangleHull t)` is the
disjoint union of the 1D open-edge local maxima along the three sides. -/
theorem localMaxSet_frontier_eq (t : Affine.Triangle ℝ Plane) :
    {p ∈ frontier (triangleHull t) | IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p} =
      openSideLocalMaxSet t 0 1 2 (by decide) (by decide) (by decide) ∪
      openSideLocalMaxSet t 1 2 0 (by decide) (by decide) (by decide) ∪
      openSideLocalMaxSet t 2 0 1 (by decide) (by decide) (by decide) := by
  rw [openSideLocalMaxSet_eq_inter_frontier, openSideLocalMaxSet_eq_inter_frontier,
    openSideLocalMaxSet_eq_inter_frontier]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨hp_fr, hmax⟩
    rw [frontier_triangleHull_eq_vertices_union_openSides] at hp_fr
    rcases hp_fr with ((⟨m, rfl⟩ | h01) | h12) | h20
    · exact absurd hmax (not_isLocalMaxOn_triDistProd_frontier_vertex t m)
    · exact Or.inl (Or.inl ⟨h01, hmax⟩)
    · exact Or.inl (Or.inr ⟨h12, hmax⟩)
    · exact Or.inr ⟨h20, hmax⟩
  · rintro ((⟨h01, hmax⟩ | ⟨h12, hmax⟩) | ⟨h20, hmax⟩)
    · exact ⟨triangleOpenSide_subset_frontier t 0 1 h01, hmax⟩
    · exact ⟨triangleOpenSide_subset_frontier t 1 2 h12, hmax⟩
    · exact ⟨triangleOpenSide_subset_frontier t 2 0 h20, hmax⟩

/-- The set of 2D local maxima of `triDistProd t` on `triangleHull t` is the disjoint union of the
1D open-edge local maxima along the three sides. -/
theorem localMaxSet_triangleHull_eq (t : Affine.Triangle ℝ Plane) :
    {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p} =
      openSideLocalMaxSet t 0 1 2 (by decide) (by decide) (by decide) ∪
      openSideLocalMaxSet t 1 2 0 (by decide) (by decide) (by decide) ∪
      openSideLocalMaxSet t 2 0 1 (by decide) (by decide) (by decide) :=
  (localMaxSet_triangleHull_eq_frontier t).trans (localMaxSet_frontier_eq t)

/-- The set of boundary local minima of `triDistProd t` on `frontier (triangleHull t)` is the
disjoint union of the three vertices and the 1D open-edge local minima along the three sides. -/
theorem localMinSet_frontier_eq (t : Affine.Triangle ℝ Plane) :
    {p ∈ frontier (triangleHull t) | IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p} =
      Set.range t.points ∪
      openSideLocalMinSet t 0 1 2 (by decide) (by decide) (by decide) ∪
      openSideLocalMinSet t 1 2 0 (by decide) (by decide) (by decide) ∪
      openSideLocalMinSet t 2 0 1 (by decide) (by decide) (by decide) := by
  rw [openSideLocalMinSet_eq_inter_frontier, openSideLocalMinSet_eq_inter_frontier,
    openSideLocalMinSet_eq_inter_frontier]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨hp_fr, hmin⟩
    rw [frontier_triangleHull_eq_vertices_union_openSides] at hp_fr
    rcases hp_fr with ((hv | h01) | h12) | h20
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inl (Or.inl (Or.inr ⟨h01, hmin⟩))
    · exact Or.inl (Or.inr ⟨h12, hmin⟩)
    · exact Or.inr ⟨h20, hmin⟩
  · rintro (((⟨m, rfl⟩ | ⟨h01, hmin⟩) | ⟨h12, hmin⟩) | ⟨h20, hmin⟩)
    · exact ⟨triangleSide_subset_frontier t m m (left_mem_triangleSide t m m),
        isLocalMinOn_triDistProd_frontier_vertex t m⟩
    · exact ⟨triangleOpenSide_subset_frontier t 0 1 h01, hmin⟩
    · exact ⟨triangleOpenSide_subset_frontier t 1 2 h12, hmin⟩
    · exact ⟨triangleOpenSide_subset_frontier t 2 0 h20, hmin⟩

end Papers.arxiv_2605_12985
