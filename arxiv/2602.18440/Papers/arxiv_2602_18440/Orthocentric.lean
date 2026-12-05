module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.MongePoint
public import Papers.arxiv_2602_18440.Background

/-!
# Orthocentric Simplices and Orthocentric Systems

This module formalizes orthocentric simplices, face-projection invariance, orthocentric systems,
Egerváry distance parameters, scaled lifted orthogonal frames, unique convex-hull interior points,
and Gram realization from Subsection 2.3 and Appendix B of Michael Puthawala, *Maximal Equidistant
Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.IsOrthocenterOf`,
  `Papers.arxiv_2602_18440.IsOrthocentricSimplex`: orthocenters and orthocentric Euclidean
  simplices, uniqueness for $d \neq 1$, and agreement with `Affine.Triangle.orthocenter`.
* `Papers.arxiv_2602_18440.altitudeFoot_eq_affineProj`,
  `Papers.arxiv_2602_18440.IsOrthocenterOf.face_affineProj`,
  `Papers.arxiv_2602_18440.IsOrthocenterOf.altitudeFoot`: invariance of orthocentrality under
  `affineProj` onto any face of a simplex and induced orthocenters at altitude feet.
* `Papers.arxiv_2602_18440.isOrthocenterOf_mongePoint_of_ortho_edges`,
  `Papers.arxiv_2602_18440.isOrthocentricSimplex_iff_altitudeFoot`,
  `Papers.arxiv_2602_18440.isOrthocentricSimplex_tfae`: equivalent characterizations of
  orthocentric $d$-simplices ($d \ge 3$) via altitude feet, Monge point, and opposite-face
  orthogonality.
* `Papers.arxiv_2602_18440.IsOrthocentricSystem`,
  `Papers.arxiv_2602_18440.IsOrthocentricSystem.injective`,
  `Papers.arxiv_2602_18440.IsOrthocentricSystem.of_isOrthocenterOf`: $(d + 2)$-point orthocentric
  systems and symmetry from a single non-coinciding orthocenter.
* `Papers.arxiv_2602_18440.liftVec`,
  `Papers.arxiv_2602_18440.isOrthocentricSystem_tfae`,
  `Papers.arxiv_2602_18440.isOrthocentricSystem_euclidean_tfae`: Egerváry, inner-product,
  and scaled column-normalized lifted orthogonal-matrix characterizations.
* `Papers.arxiv_2602_18440.existsUnique_mem_convexHull_compl_of_isOrthocentricSystem`,
  `Papers.arxiv_2602_18440.exists_vectors_inner_eq_of_sum_inv`: unique interior point in the
  convex hull of the remaining vertices and Gram realization on any $d$-dimensional subspace.

## Source correspondence

* `\label{prop:orthocenter-inv-face-proj}`: `altitudeFoot_eq_affineProj`,
  `IsOrthocenterOf.face_affineProj`, `IsOrthocenterOf.altitudeFoot`.
* `\label{def:orthocentric-simplex}`: `IsOrthocenterOf`, `IsOrthocentricSimplex`,
  `IsOrthocentricSystem`, `IsOrthocentricSystem.of_isOrthocenterOf`.
* `\label{prop:equiv-conditions-for-orthocentricity}`: `isOrthocentricSimplex_tfae`,
  `isOrthocentricSystem_tfae`, `isOrthocentricSystem_euclidean_tfae`,
  `existsUnique_mem_convexHull_compl_of_isOrthocentricSystem`, `exists_vectors_inner_eq_of_sum_inv`.

## Formalization Notes

* In Definition 2.3.11 (`arXiv:2602.18440v1`), symmetry of $(d + 2)$-point orthocentric systems
  requires $x_i$ not to coincide with any remaining vertex
  (`exists_orthocenter_coinciding_vertex_not_isOrthocentricSystem`).
* In Proposition 2.3.12 (`arXiv:2602.18440v1`, `main.tex:847–851`), the lift $p(v) = (v, 1)$
  requires a positive vertical scale $s = \sqrt{-\lambda_i} > 0$ and column normalization to form
  an orthogonal matrix (`exists_orthocentricSystem_unscaled_lift_not_orthogonal`).
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

/-! ### Section 2: Orthocentric Simplices and Orthocentric Systems -/

private lemma isOrtho_span_singleton_vectorSpan_image {ι : Type*} {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (f : ι → EuclideanSpace ℝ (Fin n)) (S : Set ι) :
    Submodule.span ℝ {v} ⟂ vectorSpan ℝ (f '' S) ↔
      ∀ k ∈ S, ∀ l ∈ S, ⟪v, f k - f l⟫_ℝ = 0 := by
  rw [Submodule.isOrtho_iff_inner_eq]
  refine ⟨fun h k hk l hl ↦ h v (Submodule.mem_span_singleton_self v) (f k - f l) ?_, ?_⟩
  · change f k -ᵥ f l ∈ vectorSpan ℝ (f '' S)
    exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem f hk) (Set.mem_image_of_mem f hl)
  · intro h u hu w hw
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    suffices h0 : ⟪v, w⟫_ℝ = 0 by rw [h0, mul_zero]
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    exact h k hk l hl

/-- A point $h \in \mathbb{R}^n$ is an orthocenter of a $d$-simplex $s$ when $h$ lies on every
altitude of $s$. -/
def IsOrthocenterOf {d n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d)
    (h : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin (d + 1), h ∈ s.altitude i

theorem isOrthocenterOf_def {d n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d)
    (h : EuclideanSpace ℝ (Fin n)) :
    IsOrthocenterOf s h = ∀ i : Fin (d + 1), h ∈ s.altitude i :=
  rfl

@[simp]
theorem isOrthocenterOf_iff {d n : ℕ} {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d}
    {h : EuclideanSpace ℝ (Fin n)} :
    IsOrthocenterOf s h ↔ ∀ i : Fin (d + 1), h ∈ s.altitude i :=
  Iff.rfl

/-- A $d$-simplex $s$ in $\mathbb{R}^n$ is orthocentric when its altitudes share a common point. -/
def IsOrthocentricSimplex {d n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) : Prop :=
  ∃ h, IsOrthocenterOf s h

theorem isOrthocentricSimplex_def {d n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) :
    IsOrthocentricSimplex s = ∃ h, IsOrthocenterOf s h :=
  rfl

@[simp]
theorem isOrthocentricSimplex_iff {d n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} :
    IsOrthocentricSimplex s ↔ ∃ h, IsOrthocenterOf s h :=
  Iff.rfl

/-- Membership in the $i$-th altitude of a simplex in terms of `affineSpan` containment and
orthogonality to the opposite face. -/
theorem mem_altitude_iff {d n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d)
    (i : Fin (d + 1)) (h : EuclideanSpace ℝ (Fin n)) :
    h ∈ s.altitude i ↔
      h ∈ affineSpan ℝ (Set.range s.points) ∧
        h - s.points i ∈ (vectorSpan ℝ (s.points '' {i}ᶜ))ᗮ := by
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk',
    direction_affineSpan, vsub_eq_sub, and_comm]

/-- Inner-product characterization of `IsOrthocenterOf`: $h$ lies in the affine span of $s$ and
$h - x_i$ is orthogonal to $x_j - x_k$ whenever $j \neq i$ and $k \neq i$. -/
theorem isOrthocenterOf_iff_mem_affineSpan_and_inner {d n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} {h : EuclideanSpace ℝ (Fin n)} :
    IsOrthocenterOf s h ↔
      h ∈ affineSpan ℝ (Set.range s.points) ∧
        ∀ i j k : Fin (d + 1), j ≠ i → k ≠ i →
          ⟪h - s.points i, s.points j - s.points k⟫_ℝ = 0 := by
  simp_rw [isOrthocenterOf_iff, mem_altitude_iff]
  refine ⟨fun ho ↦ ⟨(ho 0).1, fun i j k hj hk ↦ ?_⟩, fun ⟨hspan, hinner⟩ i ↦ ⟨hspan, ?_⟩⟩
  · have hmem : s.points j - s.points k ∈ vectorSpan ℝ (s.points '' {i}ᶜ) :=
      vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem s.points hj) (Set.mem_image_of_mem s.points hk)
    exact Submodule.inner_left_of_mem_orthogonal hmem (ho i).2
  · have ho := (isOrtho_span_singleton_vectorSpan_image (h - s.points i) s.points {i}ᶜ).mpr
      fun j hj k hk ↦ hinner i j k (by simpa using hj) (by simpa using hk)
    intro u hu; rw [real_inner_comm]
    exact ho.inner_eq (Submodule.mem_span_singleton_self _) hu

/-- Every orthocenter of a simplex lies in the affine span of its vertices. -/
theorem IsOrthocenterOf.mem_affineSpan {d n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} {h : EuclideanSpace ℝ (Fin n)}
    (ho : IsOrthocenterOf s h) : h ∈ affineSpan ℝ (Set.range s.points) :=
  (isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho).1

/-- For a $0$-simplex, its unique vertex is its unique orthocenter. -/
theorem isOrthocenterOf_zero_iff {n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) 0} {h : EuclideanSpace ℝ (Fin n)} :
    IsOrthocenterOf s h ↔ h = s.points 0 := by
  rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
  have hrange : Set.range s.points = {s.points 0} := by ext x; simp [Fin.eq_zero, eq_comm]
  rw [hrange, AffineSubspace.mem_affineSpan_singleton]
  exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, fun i j _ hj _ ↦
    absurd (Fin.eq_zero j ▸ (Fin.eq_zero i).symm) hj⟩⟩

/-- Uniqueness of the orthocenter of a $d$-simplex whenever $d \neq 1$ (covering both $d = 0$ and
$d \ge 2$). -/
theorem IsOrthocenterOf.eq {d n : ℕ} (hd : d ≠ 1)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d}
    {h₁ h₂ : EuclideanSpace ℝ (Fin n)}
    (ho₁ : IsOrthocenterOf s h₁) (ho₂ : IsOrthocenterOf s h₂) : h₁ = h₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · rw [isOrthocenterOf_zero_iff.mp ho₁, isOrthocenterOf_zero_iff.mp ho₂]
  · obtain ⟨hm₁, hin₁⟩ := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho₁
    obtain ⟨hm₂, hin₂⟩ := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho₂
    have hdiff_span : h₁ - h₂ ∈ vectorSpan ℝ (Set.range s.points) :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hm₁ hm₂
    have ho : Submodule.span ℝ {h₁ - h₂} ⟂ vectorSpan ℝ (Set.range s.points) := by
      rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
      intro j k v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      by_cases hjk : j = k
      · simp [hjk]
      · obtain ⟨i, hij, hik⟩ := Fin.exists_ne_and_ne_of_two_lt j k (by omega)
        have hsub : h₁ - h₂ = (h₁ - s.points i) - (h₂ - s.points i) := by abel
        rw [hsub, inner_sub_left, hin₁ i j k hij.symm hik.symm,
          hin₂ i j k hij.symm hik.symm, sub_zero, mul_zero]
    have hdiff_orth : h₁ - h₂ ∈ (vectorSpan ℝ (Set.range s.points))ᗮ := fun u hu ↦ by
      rw [real_inner_comm]; exact ho.inner_eq (Submodule.mem_span_singleton_self _) hu
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp
      (vectorSpan ℝ (Set.range s.points)).orthogonal_disjoint _ hdiff_span hdiff_orth)

/-- The $i$-th altitude foot of a positive-dimensional simplex agrees with `affineProj` onto the
affine span of the opposite face. -/
theorem altitudeFoot_eq_affineProj {d n : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (i : Fin (d + 1)) :
    s.altitudeFoot i = affineProj (affineSpan ℝ (s.points '' {i}ᶜ)) (s.points i) := by
  symm; rw [affineProj_eq_iff]
  refine ⟨s.altitudeFoot_mem_affineSpan_image_compl i, ?_⟩
  have hline := (s.affineSpan_pair_eq_altitude_iff i (s.altitudeFoot i)).mp
    (s.affineSpan_pair_altitudeFoot_eq_altitude i)
  have hneg : s.points i - s.altitudeFoot i = -(s.altitudeFoot i -ᵥ s.points i) := by
    simp [vsub_eq_sub]
  rw [hneg]; exact Submodule.neg_mem _ hline.2.2

/-- Orthocentrality is invariant under orthogonal projection onto any face of a simplex. -/
theorem IsOrthocenterOf.face_affineProj {d m n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} {h : EuclideanSpace ℝ (Fin n)}
    (ho : IsOrthocenterOf s h) {fs : Finset (Fin (d + 1))} (hfs : #fs = m + 1) :
    IsOrthocenterOf (s.face hfs)
      (affineProj (affineSpan ℝ (Set.range (s.face hfs).points)) h) := by
  set sf := s.face hfs with hsf
  set p := affineProj (affineSpan ℝ (Set.range sf.points)) h
  have hp_mem : p ∈ affineSpan ℝ (Set.range sf.points) := affineProj_mem _ h
  have hp_orth : h - p ∈ (vectorSpan ℝ (Set.range sf.points))ᗮ := by
    rw [← direction_affineSpan]; exact sub_affineProj_mem_orthogonal _ h
  let e := fs.orderEmbOfFin hfs
  have hsf_pts : ∀ a : Fin (m + 1), sf.points a = s.points (e a) := fun a ↦ by
    rw [hsf, Affine.Simplex.face_points]
  obtain ⟨_, hinner⟩ := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho
  rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
  refine ⟨hp_mem, fun i j k hj hk ↦ ?_⟩
  have hmem : sf.points j - sf.points k ∈ vectorSpan ℝ (Set.range sf.points) :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self k)
  have horth : ⟪h - p, sf.points j - sf.points k⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem hp_orth
  have hsplit : p - sf.points i = (h - s.points (e i)) - (h - p) := by rw [hsf_pts i]; abel
  rw [hsplit, inner_sub_left, horth, sub_zero, hsf_pts j, hsf_pts k]
  exact hinner (e i) (e j) (e k) (e.injective.ne hj) (e.injective.ne hk)

/-- In an orthocentric simplex, each altitude foot is an orthocenter of the opposite face. -/
theorem IsOrthocenterOf.altitudeFoot {d n : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} {h : EuclideanSpace ℝ (Fin n)}
    (ho : IsOrthocenterOf s h) (i : Fin (d + 1)) :
    IsOrthocenterOf (s.faceOpposite i) (s.altitudeFoot i) := by
  have hface : IsOrthocenterOf (s.faceOpposite i)
      (affineProj (affineSpan ℝ (Set.range (s.faceOpposite i).points)) h) := by
    rw [Affine.Simplex.faceOpposite]; exact ho.face_affineProj _
  have hsub : h - s.points i ∈ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
    rw [Affine.Simplex.range_faceOpposite_points, direction_affineSpan]
    exact (mem_altitude_iff s i h).mp (ho i) |>.2
  have heq : affineProj (affineSpan ℝ (Set.range (s.faceOpposite i).points)) h =
      s.altitudeFoot i := by
    rw [altitudeFoot_eq_affineProj, affineProj_eq_of_sub_mem_orthogonal hsub]
    exact affineProj_congr (by rw [Affine.Simplex.range_faceOpposite_points]) (s.points i)
  rwa [heq] at hface

/-- In an orthocentric simplex, any two vertex-disjoint edges are orthogonal. -/
theorem IsOrthocentricSimplex.inner_sub_eq_zero {d n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} (hs : IsOrthocentricSimplex s)
    {i j k l : Fin (d + 1)} (hpw : [i, j, k, l].Pairwise (· ≠ ·)) :
    ⟪s.points i - s.points j, s.points k - s.points l⟫_ℝ = 0 := by
  obtain ⟨h, ho⟩ := hs
  obtain ⟨_, hinner⟩ := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, and_true, List.Pairwise.nil] at hpw
  rcases hpw with ⟨⟨_, hik, hil⟩, ⟨hjk, hjl⟩, _⟩
  have hsplit : s.points i - s.points j = (h - s.points j) - (h - s.points i) := by abel
  rw [hsplit, inner_sub_left, hinner j k l hjk.symm hjl.symm,
    hinner i k l hik.symm hil.symm, sub_zero]

/-- Whenever every edge of an $(m + 2)$-simplex is orthogonal to its opposite $m$-face, the Monge
point of the simplex is its orthocenter. -/
theorem isOrthocenterOf_mongePoint_of_ortho_edges {m n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (m + 2)}
    (hedges : ∀ i j : Fin (m + 3), i ≠ j →
      Submodule.span ℝ {s.points i - s.points j} ⟂ vectorSpan ℝ (s.points '' {i, j}ᶜ)) :
    IsOrthocenterOf s s.mongePoint := by
  rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
  refine ⟨s.mongePoint_mem_affineSpan, fun i j k hj hk ↦ ?_⟩
  by_cases hjk : j = k
  · simp [hjk]
  · let F : Finset (Fin (m + 3)) := {j, k}ᶜ
    have hiF : i ∈ F := by simp [F, hj.symm, hk.symm]
    have hF_ne : F.Nonempty := ⟨i, hiF⟩
    have hc_mem : F.centroid ℝ s.points ∈ affineSpan ℝ (s.points '' (F : Set (Fin (m + 3)))) :=
      affineCombination_mem_affineSpan_image (s' := (F : Set (Fin (m + 3))))
        (F.sum_centroidWeights_eq_one_of_nonempty ℝ hF_ne) (fun _ h hn ↦ absurd h hn) s.points
    have hi_mem : s.points i ∈ affineSpan ℝ (s.points '' (F : Set (Fin (m + 3)))) :=
      mem_affineSpan ℝ (Set.mem_image_of_mem s.points hiF)
    have hFcoe : (F : Set (Fin (m + 3))) = {j, k}ᶜ := by ext x; simp [F, and_comm]
    have hdiff_mem : F.centroid ℝ s.points - s.points i ∈
        vectorSpan ℝ (s.points '' ({j, k}ᶜ : Set (Fin (m + 3)))) := by
      rw [← hFcoe]; exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hc_mem hi_mem
    have h1 : ⟪s.mongePoint - F.centroid ℝ s.points, s.points j - s.points k⟫_ℝ = 0 := by
      simpa [F, vsub_eq_sub] using s.inner_mongePoint_vsub_face_centroid_vsub (i₁ := j) (i₂ := k)
    have h2 : ⟪F.centroid ℝ s.points - s.points i, s.points j - s.points k⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (hedges j k hjk).inner_eq (Submodule.mem_span_singleton_self _) hdiff_mem
    have hsplit : s.mongePoint - s.points i =
        (s.mongePoint - F.centroid ℝ s.points) + (F.centroid ℝ s.points - s.points i) := by abel
    rw [hsplit, inner_add_left, h1, h2, add_zero]

/-- Every Euclidean triangle is orthocentric. -/
theorem isOrthocentricSimplex_triangle {n : ℕ}
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n))) : IsOrthocentricSimplex t :=
  ⟨t.orthocenter, fun _ ↦ t.orthocenter_mem_altitude⟩

/-- Characterization of the orthocenter of a triangle via `Affine.Triangle.orthocenter`. -/
theorem isOrthocenterOf_triangle_iff {n : ℕ}
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n)} :
    IsOrthocenterOf t h ↔ h = t.orthocenter :=
  ⟨fun ho ↦ ho.eq (by decide) (fun _ ↦ t.orthocenter_mem_altitude),
   fun heq ↦ heq ▸ fun _ ↦ t.orthocenter_mem_altitude⟩

/-- A positive-dimensional simplex is orthocentric if and only if each altitude foot is an
orthocenter of the opposite face. -/
theorem isOrthocentricSimplex_iff_altitudeFoot {d n : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) :
    IsOrthocentricSimplex s ↔
      ∀ i : Fin (d + 1), IsOrthocenterOf (s.faceOpposite i) (s.altitudeFoot i) := by
  refine ⟨fun ⟨h, ho⟩ i ↦ ho.altitudeFoot i, fun hfoot ↦ ?_⟩
  rcases d with _ | _ | m
  · exact absurd rfl (NeZero.ne 0)
  · refine ⟨s.points 0, fun i ↦ ?_⟩
    rw [mem_altitude_iff]
    refine ⟨s.mem_affineSpan_range 0, ?_⟩
    have hcompl : ({i}ᶜ : Set (Fin 2)) = {i.rev} := by ext j; fin_cases i <;> fin_cases j <;> simp
    rw [hcompl, Set.image_singleton, vectorSpan_singleton]
    intro u hu; rw [(Submodule.mem_bot ℝ).mp hu, inner_zero_left]
  · refine ⟨s.mongePoint, isOrthocenterOf_mongePoint_of_ortho_edges fun i j hij ↦ ?_⟩
    rw [isOrtho_span_singleton_vectorSpan_image]
    intro k hk l hl
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk hl
    let e : Fin (m + 2) ↪o Fin (m + 3) :=
      ({i}ᶜ : Finset (Fin (m + 3))).orderEmbOfFin (by simp [Finset.card_compl])
    have hmem_compl : ∀ x : Fin (m + 3), x ≠ i → ∃ x' : Fin (m + 2), e x' = x := fun x hxi ↦ by
      have hx_mem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; simpa using hxi
      exact hx_mem
    obtain ⟨j', hj'⟩ := hmem_compl j hij.symm
    obtain ⟨k', hk'⟩ := hmem_compl k hk.1
    obtain ⟨l', hl'⟩ := hmem_compl l hl.1
    have ho_face := (isOrthocenterOf_iff_mem_affineSpan_and_inner.mp (hfoot i)).2 j' k' l'
      (fun h ↦ hk.2 (by rw [← hk', h, hj'])) (fun h ↦ hl.2 (by rw [← hl', h, hj']))
    have hpts : ∀ a : Fin (m + 2), (s.faceOpposite i).points a = s.points (e a) := fun _ ↦ rfl
    rw [hpts j', hpts k', hpts l', hj', hk', hl'] at ho_face
    have hkl_mem : s.points k - s.points l ∈ vectorSpan ℝ (s.points '' {i}ᶜ) :=
      vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem s.points hk.1)
        (Set.mem_image_of_mem s.points hl.1)
    have hfoot_orth : s.points i - s.altitudeFoot i ∈ (vectorSpan ℝ (s.points '' {i}ᶜ))ᗮ := by
      rw [altitudeFoot_eq_affineProj, ← direction_affineSpan]
      exact sub_affineProj_mem_orthogonal _ _
    have hperp := Submodule.inner_left_of_mem_orthogonal hkl_mem hfoot_orth
    have hsplit : s.points i - s.points j =
        (s.points i - s.altitudeFoot i) + (s.altitudeFoot i - s.points j) := by abel
    rw [hsplit, inner_add_left, hperp, ho_face, add_zero]

/-- Equivalent conditions for a $d$-simplex $s$ with $d \ge 3$ to be orthocentric:
1. $s$ is orthocentric;
2. Each altitude foot of $s$ is an orthocenter of the opposite $(d - 1)$-face;
3. Every edge of $s$ is orthogonal to the opposite $(d - 2)$-face. -/
theorem isOrthocentricSimplex_tfae {d n : ℕ} [NeZero d] (hd : 3 ≤ d)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) :
    List.TFAE
      [IsOrthocentricSimplex s,
       ∀ i : Fin (d + 1), IsOrthocenterOf (s.faceOpposite i) (s.altitudeFoot i),
       ∀ i j : Fin (d + 1), i ≠ j →
         Submodule.span ℝ {s.points i - s.points j} ⟂ vectorSpan ℝ (s.points '' {i, j}ᶜ)] := by
  tfae_have 1 ↔ 2 := isOrthocentricSimplex_iff_altitudeFoot s
  tfae_have 1 → 3 := by
    intro hs i j hij
    rw [isOrtho_span_singleton_vectorSpan_image]
    intro k hk l hl
    by_cases hkl : k = l
    · simp [hkl]
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk hl
      have hpw : [i, j, k, l].Pairwise (· ≠ ·) := by
        simp [hij, hkl, Ne.symm hk.1, Ne.symm hk.2, Ne.symm hl.1, Ne.symm hl.2]
      exact hs.inner_sub_eq_zero hpw
  tfae_have 3 → 1 := by
    intro hedges
    rcases d with _ | _ | m
    · omega
    · omega
    · exact ⟨s.mongePoint, isOrthocenterOf_mongePoint_of_ortho_edges hedges⟩
  tfae_finish

/-! ### Orthocentric Systems and Egerváry Characterization -/

/-- A family of $d + 2$ points $x : \mathrm{Fin}\;(d + 2) \to \mathbb{R}^n$ forms an orthocentric
system when omitting any point $x_i$ leaves an affinely independent $(d + 1)$-tuple whose simplex
has $x_i$ as an orthocenter. -/
def IsOrthocentricSystem {d n : ℕ} (x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin (d + 2), ∃ h_ind : AffineIndependent ℝ (x ∘ i.succAbove),
    IsOrthocenterOf ⟨x ∘ i.succAbove, h_ind⟩ (x i)

theorem isOrthocentricSystem_def {d n : ℕ} (x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)) :
    IsOrthocentricSystem x =
      ∀ i : Fin (d + 2), ∃ h_ind : AffineIndependent ℝ (x ∘ i.succAbove),
        IsOrthocenterOf ⟨x ∘ i.succAbove, h_ind⟩ (x i) :=
  rfl

@[simp]
theorem isOrthocentricSystem_iff {d n : ℕ} {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} :
    IsOrthocentricSystem x ↔
      ∀ i : Fin (d + 2), ∃ h_ind : AffineIndependent ℝ (x ∘ i.succAbove),
        IsOrthocenterOf ⟨x ∘ i.succAbove, h_ind⟩ (x i) :=
  Iff.rfl

/-- Every orthocentric system of $d + 2$ points with $d \ge 1$ consists of pairwise distinct
points. -/
theorem IsOrthocentricSystem.injective {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} (hx : IsOrthocentricSystem x) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  obtain ⟨h_ind, _⟩ := hx k
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hkj.symm
  exact hne (congrArg k.succAbove (h_ind.injective hij))

private lemma inner_sum_smul_of_rank_one_diag {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin n)} {c : ℝ} {diag : Fin m → ℝ}
    (hgram : ∀ a b : Fin m, ⟪u a, u b⟫_ℝ = c + if a = b then diag b else 0)
    (w : Fin m → ℝ) (b : Fin m) :
    ⟪∑ a : Fin m, w a • u a, u b⟫_ℝ = (∑ a : Fin m, w a) * c + w b * diag b := by
  rw [sum_inner (𝕜 := ℝ)]
  have hterm : ∀ a : Fin m,
      ⟪w a • u a, u b⟫_ℝ = w a * c + if a = b then w b * diag b else 0 := fun a ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, hgram a b]
    split_ifs with hab <;> [subst hab; skip] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ b)]

private lemma egervary_gram_and_barycentric {d n : ℕ}
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} {lam : Fin (d + 2) → ℝ}
    (hlam_ne : ∀ p, lam p ≠ 0)
    (hdist : ∀ p q, p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q)
    (hsum : ∑ p, (lam p)⁻¹ = 0) (i : Fin (d + 2)) :
    (∀ a b : Fin (d + 1),
      ⟪x (i.succAbove a) - x i, x (i.succAbove b) - x i⟫_ℝ =
        lam i + if a = b then lam (i.succAbove b) else 0) ∧
    (∑ a : Fin (d + 1), -lam i * (lam (i.succAbove a))⁻¹ = 1) ∧
    Finset.univ.affineCombination ℝ (x ∘ i.succAbove)
        (fun a ↦ -lam i * (lam (i.succAbove a))⁻¹) = x i := by
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := fun a ↦ x (i.succAbove a) - x i
  have hgram : ∀ a b : Fin (d + 1),
      ⟪u a, u b⟫_ℝ = lam i + if a = b then lam (i.succAbove b) else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq,
        hdist (i.succAbove a) i (i.succAbove_ne a), add_comm]
    · rw [ite_eq_right hab, add_zero]
      have hsub : u a - u b = x (i.succAbove a) - x (i.succAbove b) := by simp [u]
      have hnorm := norm_sub_sq_real (u a) (u b)
      rw [hsub, hdist _ _ (fun h ↦ hab (i.succAbove_right_injective h)),
        hdist _ _ (i.succAbove_ne a), hdist _ _ (i.succAbove_ne b)] at hnorm
      linarith
  let w : Fin (d + 1) → ℝ := fun a ↦ -lam i * (lam (i.succAbove a))⁻¹
  have hsum_compl : ∑ a : Fin (d + 1), (lam (i.succAbove a))⁻¹ = -(lam i)⁻¹ := by
    have hs := hsum; rw [Fin.sum_univ_succAbove _ i] at hs; linarith
  have hw1 : ∑ a : Fin (d + 1), w a = 1 := by
    simp_rw [w, ← Finset.mul_sum, hsum_compl, neg_mul_neg, mul_inv_cancel₀ (hlam_ne i)]
  have hwu0 : ∑ a : Fin (d + 1), w a • u a = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sum (𝕜 := ℝ)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [inner_smul_right (𝕜 := ℝ), inner_sum_smul_of_rank_one_diag hgram w b, hw1, one_mul]
    have hlb : lam (i.succAbove b) ≠ 0 := hlam_ne (i.succAbove b)
    dsimp only [w]; field_simp [hlb]; ring
  refine ⟨hgram, hw1, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]
  simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul] at hwu0
  exact sub_eq_zero.mp hwu0

private lemma egervary_of_const_inner {d n : ℕ}
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} {i : Fin (d + 2)} {C : ℝ}
    (hC_ne : C ≠ 0) (hxi_mem : x i ∈ affineSpan ℝ (Set.range (x ∘ i.succAbove)))
    (hC_pair : ∀ a b : Fin (d + 1), a ≠ b →
      ⟪x (i.succAbove a) - x i, x (i.succAbove b) - x i⟫_ℝ = C)
    (hlam_ne_succ : ∀ a : Fin (d + 1), ‖x (i.succAbove a) - x i‖ ^ 2 - C ≠ 0)
    (hx_ne : ∀ p q : Fin (d + 2), p ≠ q → x p ≠ x q) :
    ∃ lam : Fin (d + 2) → ℝ,
      (∀ p, lam p ≠ 0) ∧ (∀ p q, p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q) ∧
      (∑ p, (lam p)⁻¹ = 0) ∧ (∀ p q, p ≠ q → 0 < lam p + lam q) := by
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := fun a ↦ x (i.succAbove a) - x i
  let lam : Fin (d + 2) → ℝ := fun j ↦ if j = i then C else ‖x j - x i‖ ^ 2 - C
  have hlam_i : lam i = C := by simp [lam]
  have hlam_succ : ∀ a : Fin (d + 1), lam (i.succAbove a) = ‖u a‖ ^ 2 - C := fun a ↦ by
    simp [lam, i.succAbove_ne a, u]
  have hgram : ∀ a b : Fin (d + 1),
      ⟪u a, u b⟫_ℝ = C + if a = b then lam (i.succAbove b) else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hlam_succ a]; ring
    · rw [ite_eq_right hab, hC_pair a b hab, add_zero]
  have hlam_ne : ∀ p : Fin (d + 2), lam p ≠ 0 := fun p ↦ by
    by_cases hp : p = i
    · rwa [hp, hlam_i]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hp; rw [hlam_succ a]; exact hlam_ne_succ a
  have hdist : ∀ p q : Fin (d + 2), p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q := fun p q hpq ↦ by
    by_cases hp : p = i
    · subst hp; rw [hlam_i, norm_sub_rev]; simp [lam, hpq.symm]
    · by_cases hq : q = i
      · subst hq; rw [hlam_i]; simp [lam, hp]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hp
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hq
        have hab : a ≠ b := fun h ↦ hpq (congrArg i.succAbove h)
        have hsub : x (i.succAbove a) - x (i.succAbove b) = u a - u b := by simp [u]
        rw [hlam_succ a, hlam_succ b, hsub, norm_sub_sq_real, hC_pair a b hab]; ring
  have hpos : ∀ p q : Fin (d + 2), p ≠ q → 0 < lam p + lam q := fun p q hpq ↦ by
    rw [← hdist p q hpq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne p q hpq))) 2
  have hsum : ∑ p : Fin (d + 2), (lam p)⁻¹ = 0 := by
    obtain ⟨w, hw1, hxi_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hxi_mem
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1] at hxi_eq
    have hwu0 : ∑ a : Fin (d + 1), w a • u a = 0 := by
      simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
      exact sub_eq_zero.mpr hxi_eq.symm
    have hw_eq : ∀ b : Fin (d + 1), w b = -C * (lam (i.succAbove b))⁻¹ := fun b ↦ by
      have hin : ⟪∑ a : Fin (d + 1), w a • u a, u b⟫_ℝ = 0 := by rw [hwu0, inner_zero_left]
      rw [inner_sum_smul_of_rank_one_diag hgram w b, hw1, one_mul] at hin
      have hlb : lam (i.succAbove b) ≠ 0 := hlam_ne (i.succAbove b)
      apply mul_right_cancel₀ hlb
      rw [mul_assoc, inv_mul_cancel₀ hlb, mul_one]; linarith
    have hsum_w : 1 = -C * ∑ b : Fin (d + 1), (lam (i.succAbove b))⁻¹ := by
      rw [← hw1, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ hw_eq b
    rw [Fin.sum_univ_succAbove _ i, hlam_i]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hC_ne)
    rw [mul_zero, mul_add, ← hsum_w, neg_mul, mul_inv_cancel₀ hC_ne]; ring
  exact ⟨lam, hlam_ne, hdist, hsum, hpos⟩

private lemma egervary_of_orthocenter {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} {i : Fin (d + 2)}
    (h_ind : AffineIndependent ℝ (x ∘ i.succAbove))
    (ho : IsOrthocenterOf ⟨x ∘ i.succAbove, h_ind⟩ (x i))
    (hne : ∀ j : Fin (d + 2), j ≠ i → x i ≠ x j) :
    ∃ lam : Fin (d + 2) → ℝ,
      (∀ p, lam p ≠ 0) ∧ (∀ p q, p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q) ∧
      (∑ p, (lam p)⁻¹ = 0) ∧ (∀ p q, p ≠ q → 0 < lam p + lam q) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d := ⟨x ∘ i.succAbove, h_ind⟩
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := fun a ↦ s.points a - x i
  have hu_ne : ∀ a : Fin (d + 1), u a ≠ 0 := fun a ↦
    sub_ne_zero.mpr (hne (i.succAbove a) (i.succAbove_ne a)).symm
  obtain ⟨hxi_mem, hinner⟩ := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp ho
  have hrow : ∀ a b c : Fin (d + 1), b ≠ a → c ≠ a → ⟪u a, u b⟫_ℝ = ⟪u a, u c⟫_ℝ := by
    intro a b c hb hc
    have hsub : s.points b - s.points c = u b - u c := by simp [u]
    have hneg : u a = -(x i - s.points a) := by simp [u]
    rw [← sub_eq_zero, ← inner_sub_right, ← hsub, hneg, inner_neg_left, hinner a b c hb hc,
      neg_zero]
  let a₀ : Fin (d + 1) := ⟨0, by omega⟩
  let a₁ : Fin (d + 1) := ⟨1, by omega⟩
  have ha01 : a₀ ≠ a₁ := by simp [a₀, a₁]
  let C : ℝ := ⟪u a₀, u a₁⟫_ℝ
  have hC_pair : ∀ a b : Fin (d + 1), a ≠ b → ⟪u a, u b⟫_ℝ = C := fun a b hab ↦ by
    by_cases ha : a = a₀
    · subst ha; exact hrow a₀ b a₁ hab.symm ha01.symm
    · by_cases hb : b = a₀
      · subst hb; rw [real_inner_comm]; exact hrow a₀ a a₁ ha ha01.symm
      · rw [hrow a b a₀ hab.symm (Ne.symm ha), real_inner_comm]
        exact hrow a₀ a a₁ ha ha01.symm
  let W := vectorSpan ℝ (Set.range s.points)
  have hu_mem : ∀ a : Fin (d + 1), u a ∈ W := fun a ↦
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (s.mem_affineSpan_range a) hxi_mem
  have hC_ne : C ≠ 0 := fun hC0 ↦ by
    let uW : Fin (d + 1) → W := fun a ↦ ⟨u a, hu_mem a⟩
    have hli : LinearIndependent ℝ uW := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hc0 : ∑ b : Fin (d + 1), c b • u b = 0 := by simpa [uW] using congrArg Subtype.val hc
      have hin0 : ⟪∑ b : Fin (d + 1), c b • u b, u a⟫_ℝ = 0 := by rw [hc0, inner_zero_left]
      rw [sum_inner (𝕜 := ℝ), Finset.sum_eq_single a] at hin0
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, mul_eq_zero] at hin0
        exact hin0.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne a)))
      · intro b _ hba; rw [inner_smul_left, RCLike.conj_to_real, hC_pair b a hba, hC0, mul_zero]
      · intro ha_mem; exact absurd (Finset.mem_univ a) ha_mem
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, s.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))] at hcard
    omega
  refine egervary_of_const_inner hC_ne hxi_mem hC_pair (fun a h0 ↦ ?_) (fun p q hpq ↦ ?_)
  · have hu_all : ∀ b : Fin (d + 1), ⟪u a, u b⟫_ℝ = C := fun b ↦ by
      by_cases hab : a = b
      · dsimp only [u, s, Function.comp_apply]
        rw [← hab, real_inner_self_eq_norm_sq, sub_eq_zero.mp h0]
      · exact hC_pair a b hab
    have ho_span : Submodule.span ℝ {u a} ⟂ W := by
      rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]
      intro b c v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
      have hbc : s.points b - s.points c = u b - u c := by simp [u]
      rw [inner_smul_left, RCLike.conj_to_real, hbc, inner_sub_right, hu_all b, hu_all c,
        sub_self, mul_zero]
    have hu_orth : u a ∈ Wᗮ := fun w hw ↦ by
      rw [real_inner_comm]; exact ho_span.inner_eq (Submodule.mem_span_singleton_self _) hw
    exact hu_ne a (Submodule.disjoint_def.mp W.orthogonal_disjoint _ (hu_mem a) hu_orth)
  · by_cases hp : p = i
    · subst hp; exact hne q hpq.symm
    · by_cases hq : q = i
      · subst hq; exact (hne p hp).symm
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hp
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hq
        exact h_ind.injective.ne fun h ↦ hpq (congrArg i.succAbove h)

private lemma isOrthocentricSystem_of_egervary {d n : ℕ}
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} {lam : Fin (d + 2) → ℝ}
    (hlam_ne : ∀ p, lam p ≠ 0)
    (hdist : ∀ p q, p ≠ q → ‖x p - x q‖ ^ 2 = lam p + lam q)
    (hsum : ∑ p, (lam p)⁻¹ = 0) :
    IsOrthocentricSystem x := by
  intro i
  obtain ⟨hgram, hw1, hxi_eq⟩ := egervary_gram_and_barycentric hlam_ne hdist hsum i
  let y := x ∘ i.succAbove
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := fun a ↦ y a - x i
  have h_ind : AffineIndependent ℝ y := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc0 hc_vsub b
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hc0] at hc_vsub
    have hcu : ∑ a : Fin (d + 1), c a • u a = 0 := by
      simp_rw [u, smul_sub, Finset.sum_sub_distrib, hc_vsub, ← Finset.sum_smul, hc0, zero_smul,
        sub_zero]
    have hin : ⟪∑ a : Fin (d + 1), c a • u a, u b⟫_ℝ = 0 := by rw [hcu, inner_zero_left]
    dsimp only [u, y, Function.comp_apply] at hin
    rw [inner_sum_smul_of_rank_one_diag hgram c b, hc0, zero_mul, zero_add, mul_eq_zero] at hin
    exact hin.resolve_right (hlam_ne (i.succAbove b))
  refine ⟨h_ind, isOrthocenterOf_iff_mem_affineSpan_and_inner.mpr ⟨?_, ?_⟩⟩
  · rw [← hxi_eq]; exact affineCombination_mem_affineSpan hw1 y
  · intro a b c hb hc
    change ⟪x i - y a, y b - y c⟫_ℝ = 0
    have h1 : x i - y a = -u a := by simp [u]
    have h2 : y b - y c = u b - u c := by simp [u]
    rw [h1, h2, inner_neg_left, inner_sub_right]
    dsimp only [u, y, Function.comp_apply]
    rw [hgram a b, hgram a c, ite_eq_right hb.symm, ite_eq_right hc.symm]; ring

/-- Symmetry constructor for orthocentric systems: for $d \ge 1$, if omitting a single point $x_i$
leaves an affinely independent simplex with orthocenter $x_i$ and $x_i$ does not coincide with any
remaining vertex, then $(x_0, \dots, x_{d + 1})$ is an orthocentric system. -/
theorem IsOrthocentricSystem.of_isOrthocenterOf {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} {i : Fin (d + 2)}
    (h_ind : AffineIndependent ℝ (x ∘ i.succAbove))
    (ho : IsOrthocenterOf ⟨x ∘ i.succAbove, h_ind⟩ (x i))
    (hne : ∀ j : Fin (d + 2), j ≠ i → x i ≠ x j) :
    IsOrthocentricSystem x := by
  obtain ⟨lam, hne_lam, hdist, hsum, _⟩ := egervary_of_orthocenter hd h_ind ho hne
  exact isOrthocentricSystem_of_egervary hne_lam hdist hsum

/-- Counterexample showing that non-coincidence (`∀ j ≠ i, x i ≠ x j`) in
`IsOrthocentricSystem.of_isOrthocenterOf` cannot be dropped: the right triangle
$(0, 0), (1, 0), (0, 1)$ in $\mathbb{R}^2$ has orthocenter $x_0 = (0, 0) = x_1$, so omitting $x_2$
leaves a repeated vertex and fails affine independence. -/
theorem exists_orthocenter_coinciding_vertex_not_isOrthocentricSystem :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∃ h_ind : AffineIndependent ℝ (x ∘ (0 : Fin 4).succAbove),
        IsOrthocenterOf ⟨x ∘ (0 : Fin 4).succAbove, h_ind⟩ (x 0)) ∧
      ¬ AffineIndependent ℝ (x ∘ (2 : Fin 4).succAbove) ∧
      ¬ IsOrthocentricSystem x := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 0], !₂[1, 0], !₂[0, 1]]
  have h_ind : AffineIndependent ℝ (x ∘ (0 : Fin 4).succAbove) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hw
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0, Fin.sum_univ_three] at hw
    rw [Fin.sum_univ_three] at hw0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw
    simp [x] at h0 h1
    intro a; fin_cases a <;> simp_all
  have ho : IsOrthocenterOf ⟨x ∘ (0 : Fin 4).succAbove, h_ind⟩ (x 0) := by
    rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
    refine ⟨mem_affineSpan ℝ (Set.mem_range_self 0), fun i j k hj hk ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [x, PiLp.inner_apply, Fin.sum_univ_two]
  have hnot_ind : ¬ AffineIndependent ℝ (x ∘ (2 : Fin 4).succAbove) := fun hind2 ↦ by
    have h01 : (0 : Fin 3) = 1 :=
      hind2.injective (rfl : (x ∘ (2 : Fin 4).succAbove) 0 = (x ∘ (2 : Fin 4).succAbove) 1)
    exact absurd h01 (by decide)
  exact ⟨x, ⟨h_ind, ho⟩, hnot_ind, fun hsys ↦ hnot_ind (hsys 2).1⟩

/-- Lift a vector $v \in \mathbb{R}^d$ by appending a final scalar coordinate $s \in \mathbb{R}$ in
$\mathbb{R}^{d + 1}$. -/
def liftVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc v.ofLp s)

theorem liftVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    liftVec v s = WithLp.toLp 2 (Fin.snoc v.ofLp s) :=
  rfl

@[simp]
theorem inner_liftVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪liftVec u s, liftVec v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  simp only [liftVec, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem norm_sq_liftVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖liftVec v s‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_liftVec, real_inner_self_eq_norm_sq]; ring

private lemma existsUnique_neg_of_sum_inv_eq_zero {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (hlam_ne : ∀ i, lam i ≠ 0) (hsum : ∑ i, (lam i)⁻¹ = 0)
    (hpos : ∀ i j, i ≠ j → 0 < lam i + lam j) :
    ∃! i : Fin (m + 2), lam i < 0 := by
  have hex : ∃ i : Fin (m + 2), lam i < 0 := by
    by_contra! hall
    have hsum_pos : 0 < ∑ i : Fin (m + 2), (lam i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (lt_of_le_of_ne (hall i) (hlam_ne i).symm))
        Finset.univ_nonempty
    linarith
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, hi, fun j hj ↦ by by_contra hji; linarith [hpos j i hji]⟩

/-- Egerváry characterization of orthocentric systems in arbitrary ambient dimension $\mathbb{R}^n$
($d \ge 1$): equivalences between `IsOrthocentricSystem x`, Egerváry parameters
$(\lambda_0, \dots, \lambda_{d + 1})$, and pairwise inner-product constancy from an inner point in
the affine span of the remaining vertices. -/
theorem isOrthocentricSystem_tfae {d n : ℕ} (hd : 1 ≤ d)
    (x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)) :
    List.TFAE
      [IsOrthocentricSystem x,
       ∃ lam : Fin (d + 2) → ℝ,
         (∀ i, lam i ≠ 0) ∧ (∀ i j, i ≠ j → ‖x i - x j‖ ^ 2 = lam i + lam j) ∧
         (∑ i, (lam i)⁻¹ = 0) ∧ (∀ i j, i ≠ j → 0 < lam i + lam j),
       ∃ (i : Fin (d + 2)) (s : ℝ),
         0 < s ∧ x i ∈ affineSpan ℝ (Set.range (x ∘ i.succAbove)) ∧
         Pairwise (fun j k : Fin (d + 1) ↦
           ⟪x (i.succAbove j) - x i, x (i.succAbove k) - x i⟫_ℝ + s ^ 2 = 0)] := by
  tfae_have 1 → 2 := fun hx ↦
    egervary_of_orthocenter hd (hx 0).1 (hx 0).2 fun _ hj ↦ (hx.injective hd).ne hj.symm
  tfae_have 2 → 1 := fun ⟨_, hne, hdist, hsum, _⟩ ↦ isOrthocentricSystem_of_egervary hne hdist hsum
  tfae_have 2 → 3 := by
    rintro ⟨lam, hne, hdist, hsum, hpos⟩
    have hsys := isOrthocentricSystem_of_egervary hne hdist hsum
    obtain ⟨i, hi_neg, _⟩ := existsUnique_neg_of_sum_inv_eq_zero hne hsum hpos
    refine ⟨i, Real.sqrt (-lam i), Real.sqrt_pos.mpr (by linarith), (hsys i).2.mem_affineSpan,
      fun j k hjk ↦ ?_⟩
    obtain ⟨hgram, _, _⟩ := egervary_gram_and_barycentric hne hdist hsum i
    rw [hgram j k, ite_eq_right hjk, add_zero, Real.sq_sqrt (by linarith)]; ring
  tfae_have 3 → 2 := by
    rintro ⟨i, s, hs_pos, hxi_mem, hpw⟩
    have hu_ne : ∀ j : Fin (d + 1), x (i.succAbove j) - x i ≠ 0 := fun j hu0 ↦ by
      let k : Fin (d + 1) := if j = 0 then ⟨1, by omega⟩ else 0
      have hjk : j ≠ k := by
        dsimp only [k]
        split_ifs with h
        · rw [h]; simp [Fin.ext_iff]
        · exact h
      have hp := hpw hjk
      dsimp only at hp
      rw [hu0, inner_zero_left, zero_add] at hp; nlinarith
    refine egervary_of_const_inner (C := -s ^ 2) (by nlinarith) hxi_mem
      (fun a b hab ↦ by linarith [hpw hab])
      (fun a ↦ by have : 0 < ‖x (i.succAbove a) - x i‖ ^ 2 + s ^ 2 := by positivity
                  linarith)
      (fun p q hpq ↦ ?_)
    by_cases hp : p = i
    · subst hp; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpq.symm
      exact fun h ↦ hu_ne k (sub_eq_zero.mpr h.symm)
    · by_cases hq : q = i
      · subst hq; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
        exact fun h ↦ hu_ne j (sub_eq_zero.mpr h)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
        have hjk : j ≠ k := fun h ↦ hpq (congrArg i.succAbove h)
        intro heq
        have hsub : (x (i.succAbove j) - x i) - (x (i.succAbove k) - x i) = 0 := by
          rw [heq]; abel
        have hn := norm_sub_sq_real (x (i.succAbove j) - x i) (x (i.succAbove k) - x i)
        rw [hsub, norm_zero] at hn
        nlinarith [hpw hjk]
  tfae_finish

/-- Four-way characterization of orthocentric systems of $d + 2$ points in $\mathbb{R}^d$
($d \ge 1$), including the scaled and column-normalized lifted orthogonal matrix condition in
$\mathbb{R}^{d + 1}$. -/
theorem isOrthocentricSystem_euclidean_tfae {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [IsOrthocentricSystem x,
       ∃ lam : Fin (d + 2) → ℝ,
         (∀ i, lam i ≠ 0) ∧ (∀ i j, i ≠ j → ‖x i - x j‖ ^ 2 = lam i + lam j) ∧
         (∑ i, (lam i)⁻¹ = 0) ∧ (∀ i j, i ≠ j → 0 < lam i + lam j),
       ∃ (i : Fin (d + 2)) (s : ℝ),
         0 < s ∧ Pairwise (fun j k : Fin (d + 1) ↦
           ⟪x (i.succAbove j) - x i, x (i.succAbove k) - x i⟫_ℝ + s ^ 2 = 0),
       ∃ (i : Fin (d + 2)) (s : ℝ),
         0 < s ∧ Matrix.of (fun r j : Fin (d + 1) ↦
           (‖liftVec (x (i.succAbove j) - x i) s‖⁻¹ •
             liftVec (x (i.succAbove j) - x i) s) r) ∈
           Matrix.orthogonalGroup (Fin (d + 1)) ℝ] := by
  tfae_have 1 ↔ 2 := (isOrthocentricSystem_tfae hd x).out 1 2
  tfae_have 1 → 3 := fun hx ↦ by
    obtain ⟨i, s, hs, _, hpw⟩ := ((isOrthocentricSystem_tfae hd x).out 1 3).mp hx
    exact ⟨i, s, hs, hpw⟩
  tfae_have 3 → 4 := by
    rintro ⟨i, s, hs_pos, hpw⟩
    refine ⟨i, s, hs_pos, ?_⟩
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun a ↦
      liftVec (x (i.succAbove a) - x i) s
    have hv_ne : ∀ a : Fin (d + 1), ‖v a‖ ≠ 0 := fun a h0 ↦ by
      have hpos : 0 < ‖v a‖ ^ 2 := by rw [norm_sq_liftVec]; positivity
      simp [h0] at hpos
    have hcol : (∑ r : Fin (d + 1), (‖v j‖⁻¹ • v j) r * (‖v k‖⁻¹ • v k) r) =
        ⟪‖v j‖⁻¹ • v j, ‖v k‖⁻¹ • v k⟫_ℝ := by simp [PiLp.inner_apply, mul_comm]
    rw [hcol, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      have hne := hv_ne j; field_simp [hne]
    · rw [ite_eq_right hjk]
      have hin : ⟪v j, v k⟫_ℝ = 0 := by simpa [v, inner_liftVec, sq] using hpw hjk
      rw [hin, mul_zero, mul_zero]
  tfae_have 4 → 3 := by
    rintro ⟨i, s, hs_pos, horth⟩
    refine ⟨i, s, hs_pos, fun j k hjk ↦ ?_⟩
    rw [Matrix.mem_orthogonalGroup_iff'] at horth
    have hentry := congrFun (congrFun horth j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_eq_right hjk] at hentry
    let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun a ↦
      liftVec (x (i.succAbove a) - x i) s
    have hv_ne : ∀ a : Fin (d + 1), ‖v a‖⁻¹ ≠ 0 := fun a ↦ inv_ne_zero fun h0 ↦ by
      have hpos : 0 < ‖v a‖ ^ 2 := by rw [norm_sq_liftVec]; positivity
      simp [h0] at hpos
    have hcol : (∑ r : Fin (d + 1), (‖v j‖⁻¹ • v j) r * (‖v k‖⁻¹ • v k) r) =
        ‖v j‖⁻¹ * (‖v k‖⁻¹ * ⟪v j, v k⟫_ℝ) := by
      have h1 : (∑ r : Fin (d + 1), (‖v j‖⁻¹ • v j) r * (‖v k‖⁻¹ • v k) r) =
          ⟪‖v j‖⁻¹ • v j, ‖v k‖⁻¹ • v k⟫_ℝ := by simp [PiLp.inner_apply, mul_comm]
      rw [h1, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hcol] at hentry
    have hvjk : ⟪v j, v k⟫_ℝ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hentry).resolve_left (hv_ne j))).resolve_left (hv_ne k)
    simpa [v, inner_liftVec, sq] using hvjk
  tfae_have 3 → 1 := by
    rintro ⟨i, s, hs_pos, hpw⟩
    have h31 := ((isOrthocentricSystem_tfae hd x).out 3 1).mp
    refine h31 ⟨i, s, hs_pos, ?_, hpw⟩
    let u : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ x (i.succAbove j) - x i
    have hgram : ∀ j k : Fin (d + 1),
        ⟪u j, u k⟫_ℝ = -s ^ 2 + if j = k then ‖u k‖ ^ 2 + s ^ 2 else 0 := fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]; ring
      · rw [ite_eq_right hjk, add_zero]; linarith [hpw hjk]
    have hnot_li : ¬ LinearIndependent ℝ u := fun hli ↦ by
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hc0, j₀, hcj₀⟩ := hnot_li
    have hS_ne : ∑ j : Fin (d + 1), c j ≠ 0 := fun hS0 ↦ by
      have hin : ⟪∑ j : Fin (d + 1), c j • u j, u j₀⟫_ℝ = 0 := by rw [hc0, inner_zero_left]
      rw [inner_sum_smul_of_rank_one_diag hgram c j₀, hS0, zero_mul, zero_add, mul_eq_zero] at hin
      have hpos : 0 < ‖u j₀‖ ^ 2 + s ^ 2 := by positivity
      exact hcj₀ (hin.resolve_right hpos.ne')
    let w : Fin (d + 1) → ℝ := fun j ↦ (∑ k, c k)⁻¹ * c j
    have hw1 : ∑ j : Fin (d + 1), w j = 1 := by simp_rw [w, ← Finset.mul_sum, inv_mul_cancel₀ hS_ne]
    have hwu0 : ∑ j : Fin (d + 1), w j • u j = 0 := by
      simp_rw [w, mul_smul, ← Finset.smul_sum, hc0, smul_zero]
    have hxi_eq : x i = Finset.univ.affineCombination ℝ (x ∘ i.succAbove) w := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]
      simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul] at hwu0
      exact (sub_eq_zero.mp hwu0).symm
    rw [hxi_eq]; exact affineCombination_mem_affineSpan hw1 (x ∘ i.succAbove)
  tfae_finish

/-- Concrete counterexample in $\mathbb{R}^2$ demonstrating that the unscaled, unnormalized lift
$p(v) = (v, 1)$ neither yields an orthogonal matrix (since $\|p(v)\|^2 = \|v\|^2 + 1 > 1$) nor
preserves column orthogonality after scaling an orthocentric system by $2$. -/
theorem exists_orthocentricSystem_unscaled_lift_not_orthogonal :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsOrthocentricSystem x ∧ IsOrthocentricSystem (fun k ↦ (2 : ℝ) • x k) ∧
      (∀ i : Fin 4, Matrix.of (fun r j : Fin 3 ↦ liftVec (x (i.succAbove j) - x i) 1 r) ∉
        Matrix.orthogonalGroup (Fin 3) ℝ) ∧
      (∀ i : Fin 4, ¬ Pairwise (fun j k : Fin 3 ↦
        ⟪liftVec ((2 : ℝ) • x (i.succAbove j) - (2 : ℝ) • x i) 1,
          liftVec ((2 : ℝ) • x (i.succAbove k) - (2 : ℝ) • x i) 1⟫_ℝ = 0)) := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 1 / 2], !₂[1, -2], !₂[-5, -2]]
  have hx : IsOrthocentricSystem x := by
    have h31 := ((isOrthocentricSystem_euclidean_tfae (by decide : 1 ≤ 2) x).out 3 1).mp
    refine h31 ⟨0, 1, zero_lt_one, fun j k hjk ↦ ?_⟩
    fin_cases j <;> fin_cases k <;>
      simp_all [x, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  let x2 : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun k ↦ (2 : ℝ) • x k
  have hx2 : IsOrthocentricSystem x2 := by
    have h31 := ((isOrthocentricSystem_euclidean_tfae (by decide : 1 ≤ 2) x2).out 3 1).mp
    refine h31 ⟨0, 2, by norm_num, fun j k hjk ↦ ?_⟩
    fin_cases j <;> fin_cases k <;>
      simp_all [x2, x, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨x, hx, hx2, fun i hmem ↦ ?_, fun i hpw ↦ ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff'] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_true, ← sq] at h00
    rw [← EuclideanSpace.real_norm_sq_eq, norm_sq_liftVec] at h00
    have hne : x (i.succAbove 0) - x i ≠ 0 :=
      sub_ne_zero.mpr ((hx.injective (by decide)).ne (i.succAbove_ne 0))
    linarith [pow_pos (norm_pos_iff.mpr hne) 2]
  · have h01 := hpw (by decide : (0 : Fin 3) ≠ 1)
    dsimp only at h01; rw [inner_liftVec] at h01
    fin_cases i <;>
      simp [x, Fin.succAbove, PiLp.inner_apply, Fin.sum_univ_two] at h01 <;> norm_num at h01

/-- In any orthocentric system of $d + 2$ points ($d \ge 1$), there is a unique index $i$ whose
point $x_i$ lies in the convex hull of the remaining $d + 1$ points. -/
theorem existsUnique_mem_convexHull_compl_of_isOrthocentricSystem {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 2) → EuclideanSpace ℝ (Fin n)} (hx : IsOrthocentricSystem x) :
    ∃! i : Fin (d + 2), x i ∈ convexHull ℝ (x '' {i}ᶜ) := by
  obtain ⟨lam, hne, hdist, hsum, hpos⟩ := ((isOrthocentricSystem_tfae hd x).out 1 2).mp hx
  obtain ⟨i₀, hi₀_neg, hi₀_uniq⟩ := existsUnique_neg_of_sum_inv_eq_zero hne hsum hpos
  have hrange_compl : ∀ i : Fin (d + 2), Set.range (x ∘ i.succAbove) = x '' {i}ᶜ := fun i ↦ by
    ext p
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨i.succAbove a, i.succAbove_ne a, ha⟩,
      fun ⟨j, hj, hp⟩ ↦ let ⟨a, ha⟩ := Fin.exists_succAbove_eq hj; ⟨a, ha ▸ hp⟩⟩
  have hconv_iff : ∀ i : Fin (d + 2), x i ∈ convexHull ℝ (x '' {i}ᶜ) ↔ lam i < 0 := fun i ↦ by
    rw [← hrange_compl i]
    obtain ⟨_, hw1, hxi_eq⟩ := egervary_gram_and_barycentric hne hdist hsum i
    let y := x ∘ i.succAbove
    let w : Fin (d + 1) → ℝ := fun a ↦ -lam i * (lam (i.succAbove a))⁻¹
    constructor
    · intro hmem
      rw [convexHull_range_eq_exists_affineCombination] at hmem
      obtain ⟨fs, w', hw'_nonneg, hw'_sum, hw'_eq⟩ := hmem
      let w'' : Fin (d + 1) → ℝ := (fs : Set (Fin (d + 1))).indicator w'
      have hw''_sum : ∑ a : Fin (d + 1), w'' a = 1 := by
        simp only [w'', Finset.mem_coe, Set.indicator_apply, ← hw'_sum]
        exact Fintype.sum_extend_by_zero fs w'
      have hw''_eq : Finset.univ.affineCombination ℝ y w'' = x i :=
        (Finset.affineCombination_indicator_subset w' y (Finset.subset_univ fs)).symm.trans hw'_eq
      have hw_eq : w'' = w :=
        (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ y).mp (hx i).1 w'' w
          hw''_sum hw1 (hw''_eq.trans hxi_eq.symm)
      have hw_nonneg : ∀ a : Fin (d + 1), 0 ≤ w a := fun a ↦ by
        rw [← hw_eq]; by_cases ha : a ∈ fs <;> simp [w'', ha, hw'_nonneg a]
      by_contra! hli_nonneg
      have hli_pos : 0 < lam i := lt_of_le_of_ne hli_nonneg (hne i).symm
      have hii₀ : i ≠ i₀ := fun h ↦ by subst h; linarith
      obtain ⟨b₀, hb₀⟩ := Fin.exists_succAbove_eq hii₀.symm
      let a : Fin (d + 1) := if b₀ = 0 then ⟨1, by omega⟩ else 0
      have ha_ne : i.succAbove a ≠ i₀ := by
        have hab₀ : a ≠ b₀ := by
          dsimp only [a]
          split_ifs with h
          · rw [h]; simp [Fin.ext_iff]
          · exact Ne.symm h
        exact fun h ↦ hab₀ (i.succAbove_right_injective (h.trans hb₀.symm))
      have hla_pos : 0 < lam (i.succAbove a) := by
        by_contra! hla_nonpos
        exact ha_ne (hi₀_uniq _ (lt_of_le_of_ne hla_nonpos (hne _)))
      linarith [hw_nonneg a, mul_neg_of_neg_of_pos (by linarith : -lam i < 0) (inv_pos.mpr hla_pos)]
    · intro hli_neg
      rw [← hxi_eq]
      refine affineCombination_mem_convexHull (fun a _ ↦ ?_) hw1
      have hla_pos : 0 < lam (i.succAbove a) := by
        by_contra! hla_nonpos
        have hla_neg := lt_of_le_of_ne hla_nonpos (hne _)
        exact i.succAbove_ne a ((hi₀_uniq _ hla_neg).trans (hi₀_uniq i hli_neg).symm)
      exact mul_nonneg (by linarith) (inv_nonneg.mpr hla_pos.le)
  exact ⟨i₀, (hconv_iff i₀).mpr hi₀_neg, fun j hj ↦ hi₀_uniq j ((hconv_iff j).mp hj)⟩

/-- Gram realization helper for Egerváry parameters: given a $d$-dimensional subspace
$W \subseteq \mathbb{R}^n$, $\lambda_{\mathrm{in}} < 0$, and positive parameters
$\lambda_0, \dots, \lambda_d > 0$ satisfying $\sum_j \lambda_j^{-1} = -\lambda_{\mathrm{in}}^{-1}$,
there exist $d + 1$ vectors $u_0, \dots, u_d \in W$ spanning $W$ with
$\langle u_j, u_k \rangle = \delta_{jk} \lambda_j + \lambda_{\mathrm{in}}$. -/
theorem exists_vectors_inner_eq_of_sum_inv {d n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : finrank ℝ W = d)
    {lam_in : ℝ} (h_in : lam_in < 0)
    {lam : Fin (d + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hsum : ∑ j, (lam j)⁻¹ = -(lam_in)⁻¹) :
    ∃ u : Fin (d + 1) → EuclideanSpace ℝ (Fin n),
      (∀ j, u j ∈ W) ∧ Submodule.span ℝ (Set.range u) = W ∧
      ∀ j k : Fin (d + 1), ⟪u j, u k⟫_ℝ = if j = k then lam j + lam_in else lam_in := by
  let w : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun j ↦ Real.sqrt (-lam_in / lam j))
  have hw_sq : ∀ j : Fin (d + 1), (w j) ^ 2 = -lam_in * (lam j)⁻¹ := fun j ↦ by
    change (Real.sqrt (-lam_in / lam j)) ^ 2 = -lam_in * (lam j)⁻¹
    rw [Real.sq_sqrt (div_nonneg (by linarith) (hlam j).le), div_eq_mul_inv]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hw_sq, ← Finset.mul_sum, hsum, neg_mul_neg, mul_inv_cancel₀ h_in.ne]
  have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := (Submodule.span ℝ {w})ᗮ
  let bH : OrthonormalBasis (Fin d) ℝ H := OrthonormalBasis.fromOrthogonalSpanSingleton d hw_ne
  let φ : H ≃ₗᵢ[ℝ] W := bH.equiv ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)) (Equiv.refl _)
  let z : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun j ↦ Real.sqrt (lam j) • H.starProjection (EuclideanSpace.single j 1)
  let zH : Fin (d + 1) → H := fun j ↦
    ⟨z j, Submodule.smul_mem H _ (Submodule.starProjection_apply_mem H _)⟩
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ (φ (zH j) : EuclideanSpace ℝ (Fin n))
  refine ⟨u, fun j ↦ (φ (zH j)).2, le_antisymm (Submodule.span_le.mpr ?_) ?_, fun j k ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (φ (zH j)).2
  · intro x hx
    let y : H := φ.symm ⟨x, hx⟩
    have hy_proj : H.starProjection (y : EuclideanSpace ℝ (Fin (d + 1))) = y :=
      Submodule.starProjection_eq_self_iff.mpr y.2
    have hy_sum : (y : EuclideanSpace ℝ (Fin (d + 1))) =
        ∑ j : Fin (d + 1), (y : EuclideanSpace ℝ (Fin (d + 1))) j •
          EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hy_z : y = ∑ j : Fin (d + 1),
        ((y : EuclideanSpace ℝ (Fin (d + 1))) j / Real.sqrt (lam j)) • zH j := by
      apply Subtype.ext
      calc
        (y : EuclideanSpace ℝ (Fin (d + 1)))
            = H.starProjection (y : EuclideanSpace ℝ (Fin (d + 1))) := hy_proj.symm
        _ = ∑ j : Fin (d + 1), (y : EuclideanSpace ℝ (Fin (d + 1))) j •
              H.starProjection (EuclideanSpace.single j 1) := by
            conv_lhs => rw [hy_sum]
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
        _ = ∑ j : Fin (d + 1),
              ((y : EuclideanSpace ℝ (Fin (d + 1))) j / Real.sqrt (lam j)) • z j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hrt : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.mpr (hlam j)).ne'
            dsimp only [z]; rw [smul_smul, div_mul_cancel₀ _ hrt]
        _ = ↑(∑ j : Fin (d + 1),
              ((y : EuclideanSpace ℝ (Fin (d + 1))) j / Real.sqrt (lam j)) • zH j) := by simp [zH]
    have hφy : φ y = ⟨x, hx⟩ := φ.apply_symm_apply ⟨x, hx⟩
    rw [hy_z, map_sum] at hφy
    have hx_eq : x = ∑ j : Fin (d + 1),
        ((y : EuclideanSpace ℝ (Fin (d + 1))) j / Real.sqrt (lam j)) • u j := by
      simpa [u] using (congrArg Subtype.val hφy).symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · have hiso : ⟪u j, u k⟫_ℝ = ⟪z j, z k⟫_ℝ := by
      change ⟪W.subtypeₗᵢ (φ (zH j)), W.subtypeₗᵢ (φ (zH k))⟫_ℝ = ⟪zH j, zH k⟫_ℝ
      rw [LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map]
    have hproj : ∀ a : Fin (d + 1),
        H.starProjection (EuclideanSpace.single a 1) =
          EuclideanSpace.single a 1 - w a • w := fun a ↦ by
      dsimp only [H]
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton (𝕜 := ℝ) hw_norm,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    rw [hiso]; dsimp only [z]
    rw [hproj j, hproj k, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hejk := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ)
      (ι := Fin (d + 1))) j k
    have hejw : ⟪EuclideanSpace.single j (1 : ℝ), w⟫_ℝ = w j := by
      simp [EuclideanSpace.inner_single_left]
    have hwek : ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = w k := by
      simp [EuclideanSpace.inner_single_right]
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm_sq]
    have hexp : ⟪EuclideanSpace.single j (1 : ℝ) - w j • w,
        EuclideanSpace.single k (1 : ℝ) - w k • w⟫_ℝ =
        (if j = k then 1 else 0) - w j * w k := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hejk, hejw, hwek, hww]; ring
    rw [hexp]
    have hprod : ∀ a : Fin (d + 1), Real.sqrt (lam a) * w a = Real.sqrt (-lam_in) := fun a ↦ by
      change Real.sqrt (lam a) * Real.sqrt (-lam_in / lam a) = Real.sqrt (-lam_in)
      rw [← Real.sqrt_mul (hlam a).le, mul_div_cancel₀ _ (hlam a).ne']
    have hprod_jk : Real.sqrt (lam j) * (Real.sqrt (lam k) * (w j * w k)) = -lam_in := by
      calc
        Real.sqrt (lam j) * (Real.sqrt (lam k) * (w j * w k))
            = (Real.sqrt (lam j) * w j) * (Real.sqrt (lam k) * w k) := by ring
        _ = Real.sqrt (-lam_in) * Real.sqrt (-lam_in) := by rw [hprod j, hprod k]
        _ = -lam_in := Real.mul_self_sqrt (by linarith)
    split_ifs with hjk
    · subst hjk; linarith [hprod_jk, Real.mul_self_sqrt (hlam j).le]
    · linarith [hprod_jk]

end Papers.arxiv_2602_18440
