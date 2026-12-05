module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2609_19343.Preliminaries
public import Papers.arxiv_2609_19343.TwoConvexAndConjugates

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Interior and Vertex Subdifferential Geometry

Subdifferential formulas and polyhedrality results for planar parabolic and affine functions at
interior points and vertices of a parabolic subdivision, formalizing the interior and vertex
parts of Section 4 of Tanmaya Karmarkar and Yves Lucet,
*"Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time"*,
`arXiv:2609.19343v1` (`biconjugate.tex`):

- **Interior subdifferentials**: singleton subdifferential of a
  convex zero-discriminant quadratic (`subdifferential_planarQuad_eq_singleton`), exact line image
  of the global subdifferential of a parabolic function
  (`iUnion_subdifferential_planarQuad_eq_line`,
  `IsParabolicFun.exists_isHyperplane_subdifferential_subset`), restriction to interior points of
  an arbitrary domain (`subdifferential_add_charIndicator_of_mem_interior`,
  `IsParabolicFun.exists_isHyperplane_interior_subdiff_subset`), and the concrete
  diagonal-segment example for $(x_0 + x_1)^2 / 4$ (`subdifferential_table1_piece4_interior_subset`,
  `vec2_half_half_mem_subdifferential_table1_piece4`).
- **Planar closed convex cone polyhedrality and vertex subdifferentials**:
  polyhedrality of every closed convex cone in `EuclideanSpace ℝ (Fin 2)`
  (`isConvexPolyhedron_of_closed_convexCone_fin2`), additive decomposition
  $\partial(g + \delta_P)(v) = \nabla g(v) + N_P(v)$ on convex sets via
  `VariationalAnalysis.convexNormalCone`
  (`subdifferential_convex_differentiable_add_charIndicator_eq`), unbounded polyhedral vertex
  subdifferentials on convex regions (`isConvexPolyhedron_and_unbounded_subdifferential_vertex`,
  `isConvexPolyhedron_and_unbounded_subdifferential_vertex_affine`), and a counterexample on an
  unbounded nonconvex parabolic region (`nonconvParabolicP`,
  `not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion`).

## Main declarations

- `Papers.arxiv_2609_19343.subdifferential_planarQuad_eq_singleton`,
  `Papers.arxiv_2609_19343.iUnion_subdifferential_planarQuad_eq_line`,
  `Papers.arxiv_2609_19343.IsParabolicFun.exists_isHyperplane_subdifferential_subset`,
  `Papers.arxiv_2609_19343.subdifferential_add_charIndicator_of_mem_interior`,
  `Papers.arxiv_2609_19343.IsParabolicFun.exists_isHyperplane_interior_subdiff_subset`,
  `Papers.arxiv_2609_19343.subdifferential_table1_piece4_interior_subset`,
  `Papers.arxiv_2609_19343.vec2_half_half_mem_subdifferential_table1_piece4`.
- `Papers.arxiv_2609_19343.isConvexPolyhedron_of_closed_convexCone_fin2`,
  `Papers.arxiv_2609_19343.subdifferential_convex_differentiable_add_charIndicator_eq`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_subdifferential_vertex`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_subdifferential_vertex_affine`,
  `Papers.arxiv_2609_19343.nonconvParabolicP`,
  `Papers.arxiv_2609_19343.not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion`.

## Source correspondence

Anchored to Section 4 (`\label{s:dom}`, lines 317–390) of
`biconjugate.tex` (`arXiv:2609.19343v1`):

- `\label{Prop-1}` (lines 330–340): `subdifferential_planarQuad_eq_singleton`,
  `iUnion_subdifferential_planarQuad_eq_line`,
  `IsParabolicFun.exists_isHyperplane_subdifferential_subset`.
- `\label{Cor-1}` & Example (lines 346–356):
  `subdifferential_add_charIndicator_of_mem_interior`,
  `IsParabolicFun.exists_isHyperplane_interior_subdiff_subset`,
  `subdifferential_table1_piece4_interior_subset`,
  `vec2_half_half_mem_subdifferential_table1_piece4`.
- `\label{Prop-2}` & Remarks (lines 360–389):
  `isConvexPolyhedron_of_closed_convexCone_fin2`,
  `subdifferential_convex_differentiable_add_charIndicator_eq`,
  `isConvexPolyhedron_and_unbounded_subdifferential_vertex`,
  `isConvexPolyhedron_and_unbounded_subdifferential_vertex_affine`, `nonconvParabolicP`,
  `nonconvParabolicP_def`, `mem_nonconvParabolicP_iff`, `isParabolicRegion_nonconvParabolicP`,
  `not_isBounded_nonconvParabolicP`, `zero_mem_extremePoints_nonconvParabolicP`,
  `isParabolicFun_sq_add`, `not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion`.

## Formalization Notes

- In `\label{Prop-2}` (line 361 of `arXiv:2609.19343v1`), polyhedrality of
  $\partial(q_p + \delta_P)(v)$ at a vertex $v$ requires convexity of $P$ (or replacing $P$ by
  $\mathrm{conv}(P)$ for nonconvex Type 3 pieces, as noted in the remark on lines 490–492). On the
  unbounded nonconvex parabolic region
  $P = \{x \in \mathbb{R}^2 \mid -x_0 \le 0,\; -x_1 \le 0,\; -x_0^2 + x_1 \le 0\}$
  (`nonconvParabolicP`) at its extreme point $0$ with $q_p(x) = (x_0 + x_1)^2$, the global
  subdifferential $\partial(q_p + \delta_P)(0)$ has curved boundary along
  $(-2 t^2, 1 + 2 t)$ ($t \ge 0$) and is not a convex polyhedron
  (`not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion`).
- In the Section 4 Example (line 355 of `arXiv:2609.19343v1`), the gradient of
  $(x_0 + x_1)^2 / 4$ lies on the diagonal line $\{s \mid s_0 - s_1 = 0\}$ between $(0, 0)$ and
  $(1, 1)$ rather than $\{s \mid s_1 = 0\}$ (`subdifferential_table1_piece4_interior_subset`,
  `vec2_half_half_mem_subdifferential_table1_piece4`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis
open scoped RealInnerProductSpace Pointwise

/-! ### 1. Interior Subdifferentials of Parabolic Functions -/

section InteriorSubdifferential

private lemma quad_homog_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : b ^ 2 - 4 * a * c = 0) (dx dy : ℝ) :
    0 ≤ a * dx ^ 2 + b * dx * dy + c * dy ^ 2 := by
  have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hb0]
    exact add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg dy))
  · have hsq : 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) =
        (2 * a * dx + b * dy) ^ 2 := by
      calc 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2)
          = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + (4 * a * c) * dy ^ 2 := by ring
        _ = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + b ^ 2 * dy ^ 2 := by rw [← hb2]
        _ = (2 * a * dx + b * dy) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a * dx + b * dy)]

private lemma planarQuad_taylor (a b c d e f₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarQuad a b c d e f₀ y - planarQuad a b c d e f₀ x -
      inner ℝ (y - x) (vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)) =
      a * (y 0 - x 0) ^ 2 + b * (y 0 - x 0) * (y 1 - x 1) + c * (y 1 - x 1) ^ 2 := by
  rw [planarQuad_apply, planarQuad_apply, inner_vec2, PiLp.sub_apply, PiLp.sub_apply,
    vec2_zero, vec2_one]
  ring

/-- For any convex zero-discriminant planar quadratic (`0 ≤ a`, `0 ≤ c`, `b ^ 2 - 4 * a * c = 0`),
the global subdifferential at `x` is the singleton containing its gradient
`(2 * a * x 0 + b * x 1 + d, b * x 0 + 2 * c * x 1 + e)`. -/
theorem subdifferential_planarQuad_eq_singleton {a b c : ℝ} (d e f₀ : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d e f₀ z : EReal)) x =
      {vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)} := by
  let gx : EuclideanSpace ℝ (Fin 2) :=
    vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)
  ext s
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    let v : EuclideanSpace ℝ (Fin 2) := s - gx
    have hv_ineq : ∀ t : ℝ,
        t * ((v 0) ^ 2 + (v 1) ^ 2) ≤
          t ^ 2 * (a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2) := fun t ↦ by
      have hsub := hs (x + t • v)
      rw [innerₗ_apply_apply] at hsub
      have htaylor := planarQuad_taylor a b c d e f₀ x (x + t • v)
      have hdiff0 : (x + t • v) 0 - x 0 = t * v 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hdiff1 : (x + t • v) 1 - x 1 = t * v 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hsub_v : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
      rw [hsub_v] at hsub htaylor
      rw [inner_vec2, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at hsub htaylor
      rw [hdiff0, hdiff1] at htaylor
      have hv0 : s 0 = v 0 + (2 * a * x 0 + b * x 1 + d) := by
        dsimp [v, gx]; simp
      have hv1 : s 1 = v 1 + (b * x 0 + 2 * c * x 1 + e) := by
        dsimp [v, gx]; simp
      rw [vec2_zero, vec2_one] at htaylor
      rw [hv0, hv1] at hsub
      have hquad : a * (t * v 0) ^ 2 + b * (t * v 0) * (t * v 1) + c * (t * v 1) ^ 2 =
          t ^ 2 * (a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2) := by ring
      rw [hquad] at htaylor
      linarith
    have hnorm0 : (v 0) ^ 2 + (v 1) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
        have hnn : 0 ≤ (v 0) ^ 2 + (v 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      let M : ℝ := a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2
      let N : ℝ := (v 0) ^ 2 + (v 1) ^ 2
      let t : ℝ := N / (2 * (|M| + 1))
      have ht_pos : 0 < t := div_pos hpos (by positivity)
      have h1 := hv_ineq t
      change t * N ≤ t ^ 2 * M at h1
      have h2 : N ≤ t * M := by nlinarith
      have h3 : t * M ≤ t * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) ht_pos.le
      have h4 : t * |M| < N := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg M]
      linarith
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact ext_vec2 (by dsimp [v] at hv0; linarith) (by dsimp [v] at hv1; linarith)
  · rintro rfl z
    rw [innerₗ_apply_apply]
    have htaylor := planarQuad_taylor a b c d e f₀ x z
    have hnn := quad_homog_nonneg ha hc hdisc (z 0 - x 0) (z 1 - x 1)
    linarith

/-- For a parabolic function `planarQuad a b c d e f₀` (`0 < a`, `0 < c`, `b ^ 2 - 4 * a * c = 0`),
the union of its subdifferentials over all of `EuclideanSpace ℝ (Fin 2)` equals the line
`{s | b * s 0 - 2 * a * s 1 - b * d + 2 * a * e = 0}`. -/
theorem iUnion_subdifferential_planarQuad_eq_line {a b c : ℝ} (d e f₀ : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0) :
    (⋃ x, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d e f₀ z : EReal)) x) =
      {s | b * s 0 - 2 * a * s 1 - b * d + 2 * a * e = 0} := by
  ext s
  simp only [Set.mem_iUnion, subdifferential_planarQuad_eq_singleton d e f₀ ha.le hc.le hdisc,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rw [vec2_zero, vec2_one]
    linear_combination x 1 * hdisc
  · intro hs
    refine ⟨vec2 ((s 0 - d) / (2 * a)) 0, ?_⟩
    apply ext_vec2
    · rw [vec2_zero, vec2_zero, vec2_one]
      field_simp [ha.ne']
      ring
    · rw [vec2_one, vec2_zero, vec2_one]
      have h2a : 2 * a ≠ 0 := by linarith
      apply mul_left_cancel₀ h2a
      calc 2 * a * s 1
          = b * s 0 - b * d + 2 * a * e := by linarith
        _ = 2 * a * (b * ((s 0 - d) / (2 * a)) + 2 * c * 0 + e) := by
              field_simp [ha.ne']; ring

/-- Every parabolic function `q_p` on `EuclideanSpace ℝ (Fin 2)` has its global subdifferential
union contained in a hyperplane (a line in `ℝ²`). -/
theorem IsParabolicFun.exists_isHyperplane_subdifferential_subset
    {q_p : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsParabolicFun q_p) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), IsHyperplane H ∧
      (⋃ x, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (q_p z : EReal)) x) ⊆ H := by
  obtain ⟨a, b, c, d, e, f₀, ha, hc, hdisc, rfl⟩ := isParabolicFun_iff.mp hq
  let α : EuclideanSpace ℝ (Fin 2) := vec2 b (-2 * a)
  have hα : α ≠ 0 := by
    intro h0
    have h1 : α 1 = 0 := by rw [h0]; rfl
    simp only [α, vec2_one] at h1
    linarith
  refine ⟨{s | inner ℝ α s - (b * d - 2 * a * e) = 0}, isHyperplane_iff.mpr ⟨α, _, hα, rfl⟩, ?_⟩
  rw [iUnion_subdifferential_planarQuad_eq_line d e f₀ ha hc hdisc]
  intro s hs
  simp only [Set.mem_ofPred_eq, inner_vec2, α, vec2_zero, vec2_one] at hs ⊢
  linarith

/-- At any interior point `x ∈ interior P` of a subset `P`, adding the characteristic indicator
`charIndicator P` to a globally convex real-valued function `g` leaves its subdifferential
unchanged. -/
theorem subdifferential_add_charIndicator_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → ℝ} {P : Set E} {x : E}
    (hg : ConvexOn ℝ Set.univ g) (hx : x ∈ interior P) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal) + charIndicator P z) x =
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) x := by
  have hxP : x ∈ P := interior_subset hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  ext s
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_coe_iff,
    charIndicator_of_mem hxP, add_zero]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  constructor
  · intro hs y
    let t : ℝ := min (1 / 2) (r / (2 * (‖y - x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let z : E := (1 - t) • x + t • y
    have hz_sub : z - x = t • (y - x) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz_mem : z ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      have hle : t * ‖y - x‖ ≤ r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have hlt : r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (y - x)]
      exact hle.trans_lt hlt
    have hsub_z := hs z
    rw [charIndicator_of_mem hz_mem, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
      hz_sub, innerₗ_apply_apply, real_inner_smul_left] at hsub_z
    have hconv_z := hg.2 (Set.mem_univ x) (Set.mem_univ y)
      (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    dsimp only [smul_eq_mul] at hconv_z
    change g z ≤ (1 - t) * g x + t * g y at hconv_z
    rw [innerₗ_apply_apply]
    have hlin : t * inner ℝ (y - x) s ≤ t * (g y - g x) := by linarith
    have hdiv := le_of_mul_le_mul_left hlin ht_pos
    linarith
  · intro hs y
    by_cases hy : y ∈ P
    · rw [charIndicator_of_mem hy, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hs y
    · rw [charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- For any parabolic function `q_p` and any planar set `P` (in particular any cell of a parabolic
subdivision), the union of the subdifferentials of `q_p + charIndicator P` over `interior P` is
contained in a hyperplane (a line in `ℝ²`). -/
theorem IsParabolicFun.exists_isHyperplane_interior_subdiff_subset
    {q_p : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsParabolicFun q_p)
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), IsHyperplane H ∧
      (⋃ x ∈ interior P, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (q_p z : EReal) + charIndicator P z) x) ⊆ H := by
  obtain ⟨H, hH, hsub⟩ := hq.exists_isHyperplane_subdifferential_subset
  refine ⟨H, hH, Set.iUnion₂_subset fun x hx ↦ ?_⟩
  rw [subdifferential_add_charIndicator_of_mem_interior hq.convexOn_univ hx]
  exact (Set.subset_iUnion _ x).trans hsub

/-- For the parabolic function $q(x) = (x_0 + x_1)^2 / 4$ restricted to any planar set
$P \subseteq \{x \mid 0 \le x_0 + x_1 \le 2\}$, the interior subdifferential union lies in the
diagonal segment `segment ℝ (vec2 0 0) (vec2 1 1)` along $\{s \mid s_0 - s_1 = 0\}$. -/
theorem subdifferential_table1_piece4_interior_subset
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ {x | 0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2}) :
    (⋃ x ∈ interior P, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator P z) x) ⊆
      segment ℝ (vec2 0 0) (vec2 1 1) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator P z) =
      fun z ↦ (planarQuad (1 / 4) (1 / 2) (1 / 4) 0 0 0 z : EReal) + charIndicator P z := by
    ext z; congr 2; rw [planarQuad_apply]; ring
  refine Set.iUnion₂_subset fun x hx s hs ↦ ?_
  have hx_bounds : 0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2 := hP (interior_subset hx)
  rw [hfun, subdifferential_add_charIndicator_of_mem_interior
    (convexOn_univ_planarQuad_of_disc_eq_zero (by norm_num) (by norm_num) (by norm_num) 0 0 0)
    hx, subdifferential_planarQuad_eq_singleton 0 0 0 (by norm_num) (by norm_num) (by norm_num),
    Set.mem_singleton_iff] at hs
  subst hs
  let t : ℝ := (x 0 + x 1) / 2
  refine ⟨1 - t, t, by dsimp [t]; linarith, by dsimp [t]; linarith, by ring, ?_⟩
  apply ext_vec2 <;> simp only [vec2_add, vec2_smul, vec2_zero, vec2_one, t] <;> ring

/-- At the interior point $x = (1 / 2, 1 / 2)$ of $\{x \mid 0 \le x_0 + x_1 \le 2\}$, the
subdifferential of $(x_0 + x_1)^2 / 4 + \delta_P$ contains $(1 / 2, 1 / 2)$, which satisfies
$s_0 - s_1 = 0$ and $s_1 = 1 / 2 \ne 0$. -/
theorem vec2_half_half_mem_subdifferential_table1_piece4 :
    vec2 (1 / 2) (1 / 2) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) +
        charIndicator {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2} z)
      (vec2 (1 / 2) (1 / 2)) ∧ (vec2 (1 / 2) (1 / 2)) 1 ≠ 0 := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2}
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 + x 1 ∧ x 0 + x 1 < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_eval_zero.add continuous_eval_one)).inter
      (isOpen_lt (continuous_eval_zero.add continuous_eval_one) continuous_const)
  have hU_sub : U ⊆ P := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hxU : vec2 (1 / 2) (1 / 2) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, vec2_zero, vec2_one]; constructor <;> norm_num
  have hx_int : vec2 (1 / 2) (1 / 2) ∈ interior P := interior_maximal hU_sub hU_open hxU
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator P z) =
      fun z ↦ (planarQuad (1 / 4) (1 / 2) (1 / 4) 0 0 0 z : EReal) + charIndicator P z := by
    ext z; congr 2; rw [planarQuad_apply]; ring
  refine ⟨?_, by simp⟩
  change vec2 (1 / 2) (1 / 2) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator P z) (vec2 (1 / 2) (1 / 2))
  rw [hfun, subdifferential_add_charIndicator_of_mem_interior
    (convexOn_univ_planarQuad_of_disc_eq_zero (by norm_num) (by norm_num) (by norm_num) 0 0 0)
    hx_int, subdifferential_planarQuad_eq_singleton 0 0 0 (by norm_num) (by norm_num) (by norm_num),
    Set.mem_singleton_iff]
  exact ext_vec2 (by simp; norm_num) (by simp; norm_num)

end InteriorSubdifferential

/-! ### 2. Planar Closed Convex Cone Polyhedrality and Vertex Subdifferentials -/

section VertexSubdifferential

private lemma ortho_decomp_fin2 {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < (u 0) ^ 2 + (u 1) ^ 2 ∧
      x = (inner ℝ x u / ((u 0) ^ 2 + (u 1) ^ 2)) • u +
        (inner ℝ x (vec2 (-u 1) (u 0)) / ((u 0) ^ 2 + (u 1) ^ 2)) • vec2 (-u 1) (u 0) ∧
      inner ℝ u (vec2 (-u 1) (u 0)) = 0 ∧
      inner ℝ u u = (u 0) ^ 2 + (u 1) ^ 2 := by
  set n : ℝ := (u 0) ^ 2 + (u 1) ^ 2
  have hn : 0 < n := by
    by_contra hle
    push Not at hle
    have hu0 : u 0 = 0 := by dsimp [n] at hle; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by dsimp [n] at hle; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hu (ext_vec2 hu0 hu1)
  refine ⟨hn, ?_, ?_, ?_⟩
  · apply ext_vec2 <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_vec2, vec2_zero, vec2_one]
    · apply mul_right_cancel₀ hn.ne'
      have hcalc : ((x 0 * u 0 + x 1 * u 1) / n * u 0 +
          (x 0 * -u 1 + x 1 * u 0) / n * -u 1) * n =
          ((x 0 * u 0 + x 1 * u 1) / n * n) * u 0 +
          ((x 0 * -u 1 + x 1 * u 0) / n * n) * (-u 1) := by ring
      rw [hcalc, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne']
      dsimp [n]; ring
    · apply mul_right_cancel₀ hn.ne'
      have hcalc : ((x 0 * u 0 + x 1 * u 1) / n * u 1 +
          (x 0 * -u 1 + x 1 * u 0) / n * u 0) * n =
          ((x 0 * u 0 + x 1 * u 1) / n * n) * u 1 +
          ((x 0 * -u 1 + x 1 * u 0) / n * n) * u 0 := by ring
      rw [hcalc, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne']
      dsimp [n]; ring
  · simp only [inner_vec2, vec2_zero, vec2_one]; ring
  · simp only [inner_vec2]; dsimp [n]; ring

private lemma add_mem_closed_convexCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have hmid := hconv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have htwo := hcone 2 (by norm_num) _ hmid
  simpa [smul_add, smul_smul] using htwo

private lemma neg_mem_of_neg_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {t : ℝ} {z : E} (ht : t < 0) (hz : t • z ∈ K) : -z ∈ K := by
  have hpos : 0 < (-t)⁻¹ := inv_pos.mpr (neg_pos.mpr ht)
  have hsc := hcone (-t)⁻¹ hpos.le _ hz
  have hmul : (-t)⁻¹ * t = -1 := by
    rw [← div_eq_inv_mul, div_eq_iff (neg_ne_zero.mpr ht.ne)]
    ring
  rwa [smul_smul, hmul, neg_one_smul] at hsc

private lemma isConvexPolyhedron_of_closed_convexCone_line
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {u : EuclideanSpace ℝ (Fin 2)} (hu_mem : u ∈ K) (hu_ne : u ≠ 0) (hnu_mem : -u ∈ K) :
    TauCeti.IsConvexPolyhedron K := by
  let w : EuclideanSpace ℝ (Fin 2) := vec2 (-u 1) (u 0)
  let n : ℝ := (u 0) ^ 2 + (u 1) ^ 2
  obtain ⟨hn, -, -, -⟩ := ortho_decomp_fin2 hu_ne 0
  have hline_u : ∀ c : ℝ, c • u ∈ K := fun c ↦ by
    rcases le_or_gt 0 c with hc | hc
    · exact hcone c hc u hu_mem
    · have hc' : 0 ≤ -c := by linarith
      simpa using hcone (-c) hc' (-u) hnu_mem
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ K ↔ (inner ℝ x w / n) • w ∈ K := fun x ↦ by
    obtain ⟨_, hx_eq, _, _⟩ := ortho_decomp_fin2 hu_ne x
    set α := inner ℝ x u / n
    set β := inner ℝ x w / n
    change x = α • u + β • w at hx_eq
    constructor
    · intro hx
      have h1 := add_mem_closed_convexCone hconv hcone hx (hline_u (-α))
      have h2 : x + (-α) • u = β • w := by rw [hx_eq, neg_smul]; abel
      rwa [h2] at h1
    · intro hβ
      have h1 := add_mem_closed_convexCone hconv hcone (hline_u α) hβ
      rwa [← hx_eq] at h1
  by_cases hpos : ∃ t : ℝ, 0 < t ∧ t • w ∈ K
  · obtain ⟨t₁, ht₁_pos, ht₁_mem⟩ := hpos
    have hw_mem : w ∈ K := by
      have hsc := hcone t₁⁻¹ (inv_pos.mpr ht₁_pos).le _ ht₁_mem
      rwa [smul_smul, inv_mul_cancel₀ ht₁_pos.ne', one_smul] at hsc
    by_cases hneg : ∃ t : ℝ, t < 0 ∧ t • w ∈ K
    · obtain ⟨t₂, ht₂_neg, ht₂_mem⟩ := hneg
      have hnw_mem : -w ∈ K := neg_mem_of_neg_smul_mem hcone ht₂_neg ht₂_mem
      have huniv : K = Set.univ := by
        ext x
        rw [hmem_iff]
        simp only [Set.mem_univ, iff_true]
        rcases le_or_gt 0 (inner ℝ x w / n) with h0 | h0
        · exact hcone _ h0 w hw_mem
        · have h0' : 0 ≤ -(inner ℝ x w / n) := by linarith
          have hsc := hcone _ h0' (-w) hnw_mem
          rwa [smul_neg, neg_smul, neg_neg] at hsc
      rw [huniv]
      exact TauCeti.isConvexPolyhedron_univ
    · push Not at hneg
      have heq : K = {x | inner ℝ (-w) x ≤ 0} := by
        ext x
        rw [hmem_iff]
        change (inner ℝ x w / n) • w ∈ K ↔ inner ℝ (-w) x ≤ 0
        rw [inner_neg_left]
        have hcomm : inner ℝ w x = inner ℝ x w := real_inner_comm x w
        rw [hcomm]
        constructor
        · intro hβ
          by_contra hlt
          have hlt' : inner ℝ x w < 0 := by linarith
          exact hneg _ (div_neg_of_neg_of_pos hlt' hn) hβ
        · intro hle
          exact hcone _ (div_nonneg (by linarith) hn.le) w hw_mem
      rw [heq]
      exact TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ (-w)).toContinuousAffineMap
  · push Not at hpos
    by_cases hneg : ∃ t : ℝ, t < 0 ∧ t • w ∈ K
    · obtain ⟨t₂, ht₂_neg, ht₂_mem⟩ := hneg
      have hnw_mem : -w ∈ K := neg_mem_of_neg_smul_mem hcone ht₂_neg ht₂_mem
      have heq : K = {x | inner ℝ w x ≤ 0} := by
        ext x
        rw [hmem_iff]
        change (inner ℝ x w / n) • w ∈ K ↔ inner ℝ w x ≤ 0
        have hcomm : inner ℝ w x = inner ℝ x w := real_inner_comm x w
        rw [hcomm]
        constructor
        · intro hβ
          by_contra hgt
          have hgt' : 0 < inner ℝ x w := not_le.mp hgt
          exact hpos _ (div_pos hgt' hn) hβ
        · intro hle
          have hd : inner ℝ x w / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hn.le
          have hsc := hcone _ (neg_nonneg.mpr hd) (-w) hnw_mem
          rwa [smul_neg, neg_smul, neg_neg] at hsc
      rw [heq]
      exact TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ w).toContinuousAffineMap
    · push Not at hneg
      have heq : K = {x | inner ℝ w x ≤ 0} ∩ {x | inner ℝ (-w) x ≤ 0} := by
        ext x
        rw [hmem_iff]
        change (inner ℝ x w / n) • w ∈ K ↔ inner ℝ w x ≤ 0 ∧ inner ℝ (-w) x ≤ 0
        rw [inner_neg_left]
        have hcomm : inner ℝ w x = inner ℝ x w := real_inner_comm x w
        rw [hcomm]
        constructor
        · intro hβ
          have h0 : inner ℝ x w / n = 0 := by
            rcases lt_trichotomy (inner ℝ x w / n) 0 with hlt | h0 | hgt
            · exact (hneg _ hlt hβ).elim
            · exact h0
            · exact (hpos _ hgt hβ).elim
          have hx0 : inner ℝ x w = 0 := by
            have hmul := congrArg (· * n) h0
            rwa [div_mul_cancel₀ _ hn.ne', zero_mul] at hmul
          exact ⟨hx0.le, by linarith⟩
        · rintro ⟨hle1, hle2⟩
          have hx0 : inner ℝ x w = 0 := by linarith
          rw [hx0, zero_div, zero_smul]
          simpa using hline_u 0
      rw [heq]
      exact (TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ w).toContinuousAffineMap).inter
        (TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ (-w)).toContinuousAffineMap)

private lemma slice_bddBelow_of_pointed_fin2
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hcl : IsClosed K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (hpt : ∀ z ∈ K, -z ∈ K → z = 0)
    {u : EuclideanSpace ℝ (Fin 2)} (hu_mem : u ∈ K) (hu_ne : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    BddBelow {t : ℝ | t • u + v ∈ K} := by
  by_contra hnot
  have hseq : ∀ m : ℕ, ∃ t : ℝ, t < -(m : ℝ) - 1 ∧ t • u + v ∈ K := fun m ↦ by
    by_contra hm
    push Not at hm
    refine hnot ⟨-(m : ℝ) - 1, fun t ht ↦ ?_⟩
    by_contra hlt
    exact hm t (not_le.mp hlt) ht
  choose t ht_lt ht_mem using hseq
  have ht_neg : ∀ m : ℕ, t m < 0 := fun m ↦ by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [ht_lt m]
  have hscaled : ∀ m : ℕ, -u + (1 / (-t m)) • v ∈ K := fun m ↦ by
    have hpos : 0 < 1 / (-t m) := one_div_pos.mpr (neg_pos.mpr (ht_neg m))
    have hsc := hcone (1 / (-t m)) hpos.le _ (ht_mem m)
    have hmul : (1 / (-t m)) * t m = -1 := by
      rw [one_div_mul_eq_div, div_eq_iff (neg_ne_zero.mpr (ht_neg m).ne)]
      ring
    rwa [smul_add, smul_smul, hmul, neg_one_smul] at hsc
  have hinv_tendsto : Tendsto (fun m : ℕ ↦ 1 / (-t m)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (one_div_pos.mpr (neg_pos.mpr (ht_neg m))).le) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : (m : ℝ) + 1 < -t m := by linarith [ht_lt m]
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hm1 h1.le
  have hlim : Tendsto (fun m : ℕ ↦ -u + (1 / (-t m)) • v) atTop (𝓝 (-u)) := by
    simpa using tendsto_const_nhds.add (hinv_tendsto.smul_const v)
  have hnu_mem : -u ∈ K := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hscaled)
  exact hu_ne (hpt u hu_mem hnu_mem)

/-- Every closed convex cone in `EuclideanSpace ℝ (Fin 2)` containing `0` is a convex polyhedron. -/
theorem isConvexPolyhedron_of_closed_convexCone_fin2
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hcl : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) :
    TauCeti.IsConvexPolyhedron K := by
  classical
  by_cases hall0 : ∀ x ∈ K, x = 0
  · have heq : K = ({x | inner ℝ (vec2 1 0) x ≤ 0} ∩ {x | inner ℝ (vec2 (-1) 0) x ≤ 0}) ∩
        ({x | inner ℝ (vec2 0 1) x ≤ 0} ∩ {x | inner ℝ (vec2 0 (-1)) x ≤ 0}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_vec2, vec2_zero, vec2_one]
      constructor
      · intro hx; rw [hall0 x hx]; simp
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have hx0 : x = vec2 0 0 := ext_vec2 (by simp; linarith) (by simp; linarith)
        rw [vec2_zero_zero] at hx0
        rwa [hx0]
    rw [heq]
    exact ((TauCeti.isConvexPolyhedron_setOf_le
        (innerSL ℝ (vec2 1 0)).toContinuousAffineMap).inter
      (TauCeti.isConvexPolyhedron_setOf_le
        (innerSL ℝ (vec2 (-1) 0)).toContinuousAffineMap)).inter
      ((TauCeti.isConvexPolyhedron_setOf_le
        (innerSL ℝ (vec2 0 1)).toContinuousAffineMap).inter
      (TauCeti.isConvexPolyhedron_setOf_le
        (innerSL ℝ (vec2 0 (-1))).toContinuousAffineMap))
  · push Not at hall0
    by_cases hline : ∃ u ∈ K, u ≠ 0 ∧ -u ∈ K
    · obtain ⟨u, hu_mem, hu_ne, hnu_mem⟩ := hline
      exact isConvexPolyhedron_of_closed_convexCone_line hconv hcone hu_mem hu_ne hnu_mem
    · push Not at hline
      have hpt : ∀ z ∈ K, -z ∈ K → z = 0 := fun z hz hnz ↦ by
        by_contra hzne; exact hline z hz hzne hnz
      obtain ⟨u, hu_mem, hu_ne⟩ := hall0
      let w : EuclideanSpace ℝ (Fin 2) := vec2 (-u 1) (u 0)
      let n : ℝ := (u 0) ^ 2 + (u 1) ^ 2
      obtain ⟨hn, -, huw, huu⟩ := ortho_decomp_fin2 hu_ne 0
      change 0 < n at hn
      change inner ℝ u w = 0 at huw
      change inner ℝ u u = n at huu
      let S_pos : Set ℝ := {t : ℝ | t • u + w ∈ K}
      let S_neg : Set ℝ := {t : ℝ | t • u - w ∈ K}
      have hS_pos_cl : IsClosed S_pos :=
        hcl.preimage ((continuous_id.smul continuous_const).add continuous_const)
      have hS_neg_cl : IsClosed S_neg :=
        hcl.preimage ((continuous_id.smul continuous_const).sub continuous_const)
      have hS_pos_bdd : BddBelow S_pos :=
        slice_bddBelow_of_pointed_fin2 hcl hcone hpt hu_mem hu_ne w
      have hS_neg_bdd : BddBelow S_neg := by
        convert slice_bddBelow_of_pointed_fin2 hcl hcone hpt hu_mem hu_ne (-w) using 1
        ext t; simp [S_neg, sub_eq_add_neg]
      have hS_pos_up : ∀ t ∈ S_pos, ∀ t' : ℝ, t ≤ t' → t' ∈ S_pos := fun t ht t' htt' ↦ by
        have h1 := add_mem_closed_convexCone hconv hcone ht
          (hcone (t' - t) (sub_nonneg.mpr htt') u hu_mem)
        have h2 : (t • u + w) + (t' - t) • u = t' • u + w := by rw [sub_smul]; abel
        rwa [h2] at h1
      have hS_neg_up : ∀ t ∈ S_neg, ∀ t' : ℝ, t ≤ t' → t' ∈ S_neg := fun t ht t' htt' ↦ by
        have h1 := add_mem_closed_convexCone hconv hcone ht
          (hcone (t' - t) (sub_nonneg.mpr htt') u hu_mem)
        have h2 : (t • u - w) + (t' - t) • u = t' • u - w := by rw [sub_smul]; abel
        rwa [h2] at h1
      have hx_w0 : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ x w = 0 →
          (x ∈ K ↔ 0 ≤ inner ℝ x u) := fun x hxw ↦ by
        obtain ⟨_, hx_eq, _, _⟩ := ortho_decomp_fin2 hu_ne x
        change x = (inner ℝ x u / n) • u + (inner ℝ x w / n) • w at hx_eq
        rw [hxw, zero_div, zero_smul, add_zero] at hx_eq
        constructor
        · intro hx
          by_contra hneg_xu
          have hneg' : inner ℝ x u < 0 := not_le.mp hneg_xu
          have hdiv_neg : inner ℝ x u / n < 0 := div_neg_of_neg_of_pos hneg' hn
          have hnu : -u ∈ K := neg_mem_of_neg_smul_mem hcone hdiv_neg (hx_eq ▸ hx)
          exact hu_ne (hpt u hu_mem hnu)
        · intro hge
          rw [hx_eq]
          exact hcone _ (div_nonneg hge hn.le) u hu_mem
      have hx_wpos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < inner ℝ x w →
          (x ∈ K ↔ inner ℝ x u / inner ℝ x w ∈ S_pos) := fun x hxw ↦ by
        obtain ⟨_, hx_eq, _, _⟩ := ortho_decomp_fin2 hu_ne x
        set α := inner ℝ x u / n
        set β := inner ℝ x w / n
        change x = α • u + β • w at hx_eq
        have hβ_pos : 0 < β := div_pos hxw hn
        have hratio : inner ℝ x u / inner ℝ x w = α / β := by
          dsimp [α, β]
          rw [div_div_div_cancel_right₀ hn.ne']
        have hx_ray : x = β • ((α / β) • u + w) := by
          rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ_pos.ne']; exact hx_eq
        rw [hratio]
        refine ⟨fun hx ↦ ?_, fun hmem ↦ hx_ray ▸ hcone β hβ_pos.le _ hmem⟩
        have hsc := hcone β⁻¹ (inv_pos.mpr hβ_pos).le _ (hx_ray ▸ hx)
        rwa [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul] at hsc
      have hx_wneg : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ x w < 0 →
          (x ∈ K ↔ inner ℝ x u / (-inner ℝ x w) ∈ S_neg) := fun x hxw ↦ by
        obtain ⟨_, hx_eq, _, _⟩ := ortho_decomp_fin2 hu_ne x
        set α := inner ℝ x u / n
        set γ := -inner ℝ x w / n
        change x = α • u + (inner ℝ x w / n) • w at hx_eq
        have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hxw) hn
        have hratio : inner ℝ x u / (-inner ℝ x w) = α / γ := by
          dsimp [α, γ]
          rw [div_div_div_cancel_right₀ hn.ne']
        have hx_ray : x = γ • ((α / γ) • u - w) := by
          rw [smul_sub, smul_smul, mul_div_cancel₀ _ hγ_pos.ne']
          have hγw : -(γ • w) = (inner ℝ x w / n) • w := by
            dsimp [γ]; rw [neg_div, neg_smul, neg_neg]
          rw [sub_eq_add_neg, hγw]; exact hx_eq
        rw [hratio]
        refine ⟨fun hx ↦ ?_, fun hmem ↦ hx_ray ▸ hcone γ hγ_pos.le _ hmem⟩
        have hsc := hcone γ⁻¹ (inv_pos.mpr hγ_pos).le _ (hx_ray ▸ hx)
        rwa [smul_smul, inv_mul_cancel₀ hγ_pos.ne', one_smul] at hsc
      let g_pos : Set (EuclideanSpace ℝ (Fin 2)) :=
        if S_pos.Nonempty then {x | inner ℝ (sInf S_pos • w - u) x ≤ 0}
        else {x | inner ℝ w x ≤ 0}
      let g_neg : Set (EuclideanSpace ℝ (Fin 2)) :=
        if S_neg.Nonempty then {x | inner ℝ (-(sInf S_neg • w) - u) x ≤ 0}
        else {x | inner ℝ (-w) x ≤ 0}
      let g_mid : Set (EuclideanSpace ℝ (Fin 2)) :=
        if ¬ S_pos.Nonempty ∧ ¬ S_neg.Nonempty then {x | inner ℝ (-u) x ≤ 0} else Set.univ
      have hg_pos_poly : TauCeti.IsConvexPolyhedron g_pos := by
        dsimp only [g_pos]; split_ifs <;>
          exact TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ _).toContinuousAffineMap
      have hg_neg_poly : TauCeti.IsConvexPolyhedron g_neg := by
        dsimp only [g_neg]; split_ifs <;>
          exact TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ _).toContinuousAffineMap
      have hg_mid_poly : TauCeti.IsConvexPolyhedron g_mid := by
        dsimp only [g_mid]; split_ifs
        · exact TauCeti.isConvexPolyhedron_setOf_le (innerSL ℝ (-u)).toContinuousAffineMap
        · exact TauCeti.isConvexPolyhedron_univ
      have hsum_sInf : S_pos.Nonempty → S_neg.Nonempty → 0 ≤ sInf S_pos + sInf S_neg := by
        intro h1 h2
        have hm1 : sInf S_pos ∈ S_pos := hS_pos_cl.csInf_mem h1 hS_pos_bdd
        have hm2 : sInf S_neg ∈ S_neg := hS_neg_cl.csInf_mem h2 hS_neg_bdd
        have hsum_mem := add_mem_closed_convexCone hconv hcone hm1 hm2
        have hsum_eq : (sInf S_pos • u + w) + (sInf S_neg • u - w) =
            (sInf S_pos + sInf S_neg) • u := by rw [add_smul]; abel
        rw [hsum_eq] at hsum_mem
        have hw0 : inner ℝ ((sInf S_pos + sInf S_neg) • u) w = 0 := by
          rw [real_inner_smul_left, huw, mul_zero]
        have hu_nn := (hx_w0 _ hw0).mp hsum_mem
        rw [real_inner_smul_left, huu] at hu_nn
        exact nonneg_of_mul_nonneg_left hu_nn hn
      have heq_K : K = (g_mid ∩ g_pos) ∩ g_neg := by
        ext x
        simp only [Set.mem_inter_iff]
        have hg_pos_iff : x ∈ g_pos ↔
            (if S_pos.Nonempty then sInf S_pos * inner ℝ x w ≤ inner ℝ x u
             else inner ℝ x w ≤ 0) := by
          dsimp only [g_pos]
          split_ifs with hp
          · simp only [Set.mem_ofPred_eq, inner_sub_left, real_inner_smul_left,
              real_inner_comm w x, real_inner_comm u x, sub_nonpos]
          · simp only [Set.mem_ofPred_eq, real_inner_comm w x]
        have hg_neg_iff : x ∈ g_neg ↔
            (if S_neg.Nonempty then -(sInf S_neg * inner ℝ x w) ≤ inner ℝ x u
             else 0 ≤ inner ℝ x w) := by
          dsimp only [g_neg]
          split_ifs with hn_ne
          · simp only [Set.mem_ofPred_eq, inner_sub_left, inner_neg_left,
              real_inner_smul_left, real_inner_comm w x, real_inner_comm u x, sub_nonpos]
          · simp only [Set.mem_ofPred_eq, inner_neg_left, real_inner_comm w x, neg_nonpos]
        have hg_mid_iff : x ∈ g_mid ↔
            (if ¬ S_pos.Nonempty ∧ ¬ S_neg.Nonempty then 0 ≤ inner ℝ x u else True) := by
          dsimp only [g_mid]
          split_ifs
          · simp only [Set.mem_ofPred_eq, inner_neg_left, real_inner_comm u x, neg_nonpos]
          · simp
        rw [hg_mid_iff, hg_pos_iff, hg_neg_iff]
        rcases lt_trichotomy (inner ℝ x w) 0 with hxw_neg | hxw_zero | hxw_pos
        · rw [hx_wneg x hxw_neg]
          by_cases hn_ne : S_neg.Nonempty
          · have hm2 : sInf S_neg ∈ S_neg := hS_neg_cl.csInf_mem hn_ne hS_neg_bdd
            have hmem_iff : inner ℝ x u / (-inner ℝ x w) ∈ S_neg ↔
                -(sInf S_neg * inner ℝ x w) ≤ inner ℝ x u := by
              constructor
              · intro hm
                have hle := csInf_le hS_neg_bdd hm
                rw [le_div_iff₀ (neg_pos.mpr hxw_neg)] at hle; linarith
              · intro hle
                apply hS_neg_up (sInf S_neg) hm2
                rw [le_div_iff₀ (neg_pos.mpr hxw_neg)]; linarith
            rw [hmem_iff]
            by_cases hp_ne : S_pos.Nonempty
            · simp only [hp_ne, hn_ne, not_true_eq_false, and_self, ↓reduceIte, true_and]
              refine ⟨fun hle ↦ ⟨?_, hle⟩, fun h ↦ h.2⟩
              have hsum := hsum_sInf hp_ne hn_ne
              have hmul : sInf S_pos * inner ℝ x w ≤ -(sInf S_neg * inner ℝ x w) := by
                nlinarith
              exact hmul.trans hle
            · simp only [hp_ne, hn_ne, not_true_eq_false, and_false, ↓reduceIte, true_and]
              exact ⟨fun hle ↦ ⟨hxw_neg.le, hle⟩, fun h ↦ h.2⟩
          · simp only [hn_ne, ↓reduceIte]
            constructor
            · intro hm; exact (hn_ne ⟨_, hm⟩).elim
            · rintro ⟨_, hge⟩; linarith
        · rw [hx_w0 x hxw_zero, hxw_zero]
          by_cases hp_ne : S_pos.Nonempty <;> by_cases hn_ne : S_neg.Nonempty <;>
            simp [hp_ne, hn_ne]
        · rw [hx_wpos x hxw_pos]
          by_cases hp_ne : S_pos.Nonempty
          · have hm1 : sInf S_pos ∈ S_pos := hS_pos_cl.csInf_mem hp_ne hS_pos_bdd
            have hmem_iff : inner ℝ x u / inner ℝ x w ∈ S_pos ↔
                sInf S_pos * inner ℝ x w ≤ inner ℝ x u := by
              constructor
              · intro hm
                have hle := csInf_le hS_pos_bdd hm
                rw [le_div_iff₀ hxw_pos] at hle; linarith
              · intro hle
                apply hS_pos_up (sInf S_pos) hm1
                rw [le_div_iff₀ hxw_pos]; linarith
            rw [hmem_iff]
            by_cases hn_ne : S_neg.Nonempty
            · simp only [hp_ne, hn_ne, not_true_eq_false, and_self, ↓reduceIte, true_and]
              refine ⟨fun hle ↦ ⟨hle, ?_⟩, fun h ↦ h.1⟩
              have hsum := hsum_sInf hp_ne hn_ne
              have hmul : -(sInf S_neg * inner ℝ x w) ≤ sInf S_pos * inner ℝ x w := by
                nlinarith
              exact hmul.trans hle
            · simp only [hp_ne, hn_ne, not_true_eq_false, false_and, ↓reduceIte, true_and]
              exact ⟨fun hle ↦ ⟨hle, hxw_pos.le⟩, fun h ↦ h.1⟩
          · simp only [hp_ne, ↓reduceIte]
            constructor
            · intro hm; exact (hp_ne ⟨_, hm⟩).elim
            · rintro ⟨⟨_, hle⟩, _⟩; linarith
      rw [heq_K]
      exact (hg_mid_poly.inter hg_pos_poly).inter hg_neg_poly

private lemma convex_sub_translate_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g₀ : E) (S : Set E) :
    (fun n ↦ g₀ + n) '' S =
      ({ toAffineMap :=
          { toFun := fun s ↦ s - g₀
            linear := LinearMap.id
            map_vadd' := fun p v ↦ by simp [vadd_eq_add]; abel }
         cont := continuous_id.sub continuous_const } : E →ᴬ[ℝ] E) ⁻¹' S := by
  ext s
  simp only [Set.mem_image, Set.mem_preimage]
  change (∃ n ∈ S, g₀ + n = s) ↔ s - g₀ ∈ S
  exact ⟨fun ⟨n, hn, hs⟩ ↦ by subst hs; simpa using hn, fun hs ↦ ⟨s - g₀, hs, by abel⟩⟩

/-- For a globally convex differentiable function `g` on `EuclideanSpace ℝ (Fin 2)` and a **convex**
set `P` containing `v`, the subdifferential of `g + charIndicator P` at `v` equals the translated
normal cone `(fun n ↦ grad v + n) '' convexNormalCone P v`. -/
theorem subdifferential_convex_differentiable_add_charIndicator_eq
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hg : ConvexOn ℝ Set.univ g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hP : Convex ℝ P) (hv : v ∈ P) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (g x : EReal) + charIndicator P x) v =
      (fun n ↦ grad v + n) '' convexNormalCone P v := by
  ext s
  rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem hv, add_zero]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    Set.mem_image]
  constructor
  · intro hs
    refine ⟨s - grad v, mem_convexNormalCone_iff.mpr ⟨hv, fun y hy ↦ ?_⟩, by abel⟩
    have hline : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t * inner ℝ (s - grad v) (y - v) ≤
          g (v + t • (y - v)) - g v - t * inner ℝ (grad v) (y - v) := fun t ht0 ht1 ↦ by
      have hz_mem : v + t • (y - v) ∈ P := by
        have hz_eq : v + t • (y - v) = (1 - t) • v + t • y := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hz_eq]
        exact hP hv hy (by linarith) ht0.le (by ring)
      have hsub := hs (v + t • (y - v))
      rw [charIndicator_of_mem hz_mem, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
        add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hsub
      have hcomm : inner ℝ (y - v) s = inner ℝ s (y - v) := real_inner_comm _ _
      rw [hcomm] at hsub
      rw [inner_sub_left]
      linarith
    by_contra hpos
    have hpos' : 0 < inner ℝ (s - grad v) (y - v) := not_le.mp hpos
    by_cases hyv : y = v
    · subst hyv; simp at hpos'
    · have hnorm_pos : 0 < ‖y - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyv)
      let ε : ℝ := inner ℝ (s - grad v) (y - v) / (2 * ‖y - v‖)
      have hε_pos : 0 < ε := div_pos hpos' (by positivity)
      have hlittle := (hasGradientAt_iff_isLittleO.mp (hgrad v)).def hε_pos
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hlittle
      let t : ℝ := min (1 / 2) (δ / (2 * ‖y - v‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hdist : dist (v + t • (y - v)) v < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        calc t * ‖y - v‖
            ≤ δ / (2 * ‖y - v‖) * ‖y - v‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
          _ = δ / 2 := by field_simp [hnorm_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hb := hball hdist
      rw [add_sub_cancel_left, inner_smul_right, Real.norm_eq_abs, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos] at hb
      have hub := (abs_le.mp hb).2
      have hl := hline t ht_pos ht_le1
      have hε_mul : ε * (t * ‖y - v‖) = t * (inner ℝ (s - grad v) (y - v) / 2) := by
        dsimp [ε]; field_simp [hnorm_pos.ne']
      rw [hε_mul] at hub
      have h1 : t * inner ℝ (s - grad v) (y - v) ≤ t * (inner ℝ (s - grad v) (y - v) / 2) :=
        hl.trans hub
      have h2 := le_of_mul_le_mul_left h1 ht_pos
      linarith
  · rintro ⟨n, hn, rfl⟩ x'
    by_cases hx' : x' ∈ P
    · rw [charIndicator_of_mem hx', add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
        innerₗ_apply_apply]
      have hn_le : inner ℝ n (x' - v) ≤ 0 := (mem_convexNormalCone_iff.mp hn).2 x' hx'
      have hg_grad : inner ℝ (grad v) (x' - v) ≤ g x' - g v := by
        by_contra hlt
        have hgap_pos : 0 < inner ℝ (grad v) (x' - v) - (g x' - g v) := by linarith
        by_cases hxv : x' = v
        · subst hxv; simp at hgap_pos
        · have hnorm_pos : 0 < ‖x' - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv)
          let ε : ℝ := (inner ℝ (grad v) (x' - v) - (g x' - g v)) / (2 * ‖x' - v‖)
          have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
          have hlittle := (hasGradientAt_iff_isLittleO.mp (hgrad v)).def hε_pos
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hlittle
          let t : ℝ := min (1 / 2) (δ / (2 * ‖x' - v‖))
          have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
          have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
          have hdist : dist (v + t • (x' - v)) v < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
            calc t * ‖x' - v‖
                ≤ δ / (2 * ‖x' - v‖) * ‖x' - v‖ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
              _ = δ / 2 := by field_simp [hnorm_pos.ne']
              _ < δ := half_lt_self hδ_pos
          have hb := hball hdist
          rw [add_sub_cancel_left, inner_smul_right, Real.norm_eq_abs, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht_pos] at hb
          have hlb := (abs_le.mp hb).1
          have hz_eq : v + t • (x' - v) = (1 - t) • v + t • x' := by
            rw [sub_smul, one_smul, smul_sub]; abel
          have hconv := hg.2 (Set.mem_univ v) (Set.mem_univ x')
            (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
          dsimp only [smul_eq_mul] at hconv
          rw [← hz_eq] at hconv
          have hconv_sub : g (v + t • (x' - v)) - g v ≤ t * (g x' - g v) := by linarith
          have hε_mul : ε * (t * ‖x' - v‖) =
              t * ((inner ℝ (grad v) (x' - v) - (g x' - g v)) / 2) := by
            dsimp [ε]; field_simp [hnorm_pos.ne']
          rw [hε_mul] at hlb
          have hcontra_t : t * (inner ℝ (grad v) (x' - v) - (g x' - g v)) ≤
              t * ((inner ℝ (grad v) (x' - v) - (g x' - g v)) / 2) := by linarith
          have hcontra := le_of_mul_le_mul_left hcontra_t ht_pos
          linarith
      have hcomm : inner ℝ (x' - v) (grad v + n) = inner ℝ (grad v + n) (x' - v) :=
        real_inner_comm _ _
      rw [hcomm, inner_add_left]
      linarith
    · rw [charIndicator_of_notMem hx', EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

private lemma not_isBounded_convexNormalCone_of_mem_extremePoints
    {P : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hP : Convex ℝ P) (hv : v ∈ extremePoints ℝ P) :
    ¬ Bornology.IsBounded (convexNormalCone P v) := by
  have hv_mem : v ∈ P := hv.1
  have hex_ray : ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ w ∈ convexNormalCone P v := by
    by_cases hint : (interior P).Nonempty
    · have hv_not_int : v ∉ interior P := by
        intro hv_in
        obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_in)
        let u : EuclideanSpace ℝ (Fin 2) := vec2 (r / 2) 0
        have hu_ne : u ≠ 0 := by
          intro h0
          have h00 : u 0 = 0 := by rw [h0]; rfl
          simp only [u, vec2_zero] at h00
          linarith
        have hmem1 : v + u ∈ P := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hnorm : ‖u‖ = r / 2 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [u, vec2_zero, vec2_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
              abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (half_pos hr_pos).le]
          linarith
        have hmem2 : v - u ∈ P := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          have hnorm : ‖u‖ = r / 2 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [u, vec2_zero, vec2_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
              abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (half_pos hr_pos).le]
          linarith
        have hseg : v ∈ openSegment ℝ (v + u) (v - u) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            rw [smul_add, smul_sub]; abel_nf; module⟩
        have heq := hv.2 hmem1 hmem2 hseg
        exact hu_ne (by simpa using heq)
      obtain ⟨f, hf_ne, hf_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point hP hv_not_int hint
      let w : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ _).symm f
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hf_ne
        ext x
        have hx : InnerProductSpace.toDual ℝ _ w x = f x := by
          simp [w]
        rw [← hx, hw0, map_zero, zero_apply]
      refine ⟨w, hw_ne, mem_convexNormalCone_iff.mpr ⟨hv_mem, fun y hy ↦ ?_⟩⟩
      have hfy : inner ℝ w (y - v) = f y - f v := by
        rw [inner_sub_right]
        have h1 : inner ℝ w y = f y := by
          change InnerProductSpace.toDual ℝ _ w y = f y; simp [w]
        have h2 : inner ℝ w v = f v := by
          change InnerProductSpace.toDual ℝ _ w v = f v; simp [w]
        rw [h1, h2]
      linarith [hf_le y hy]
    · by_cases hall : ∀ y ∈ P, y = v
      · refine ⟨vec2 1 0, fun h0 ↦ by
          have := congrArg (fun z ↦ z 0) h0; simp at this,
          mem_convexNormalCone_iff.mpr ⟨hv_mem, fun y hy ↦ by
            rw [hall y hy, sub_self, inner_zero_right]⟩⟩
      · push Not at hall
        obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hall
        let u : EuclideanSpace ℝ (Fin 2) := y₀ - v
        have hu_ne : u ≠ 0 := sub_ne_zero.mpr hy₀_ne
        let w : EuclideanSpace ℝ (Fin 2) := vec2 (-u 1) (u 0)
        obtain ⟨hn, -, huw, -⟩ := ortho_decomp_fin2 hu_ne 0
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hw00 : w 0 = 0 := by rw [hw0]; rfl
          have hw01 : w 1 = 0 := by rw [hw0]; rfl
          simp only [w, vec2_zero, vec2_one] at hw00 hw01
          exact hu_ne (ext_vec2 (by simpa using hw01) (by simpa using neg_eq_zero.mp hw00))
        by_cases hpos_pt : ∃ z₁ ∈ P, 0 < inner ℝ w (z₁ - v)
        · by_cases hneg_pt : ∃ z₂ ∈ P, inner ℝ w (z₂ - v) < 0
          · obtain ⟨z₁, hz₁_mem, hz₁_pos⟩ := hpos_pt
            obtain ⟨z₂, hz₂_mem, hz₂_neg⟩ := hneg_pt
            exfalso
            apply hint
            let d₁ : EuclideanSpace ℝ (Fin 2) := z₁ - v
            let det : ℝ := u 0 * d₁ 1 - u 1 * d₁ 0
            have hdet : det = inner ℝ w d₁ := by
              simp only [det, w, inner_vec2, vec2_zero, vec2_one]; ring
            have hdet_pos : 0 < det := hdet.symm ▸ hz₁_pos
            let B₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
              fun x ↦ ((x 0 - v 0) * d₁ 1 - (x 1 - v 1) * d₁ 0) / det
            let B₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
              fun x ↦ (u 0 * (x 1 - v 1) - u 1 * (x 0 - v 0)) / det
            let U : Set (EuclideanSpace ℝ (Fin 2)) :=
              {x | 0 < B₁ x ∧ 0 < B₂ x ∧ B₁ x + B₂ x < 1}
            have hB₁_cont : Continuous B₁ := by
              dsimp [B₁]
              exact (((continuous_eval_zero.sub continuous_const).mul continuous_const).sub
                ((continuous_eval_one.sub continuous_const).mul continuous_const)).div_const det
            have hB₂_cont : Continuous B₂ := by
              dsimp [B₂]
              exact (((continuous_const.mul (continuous_eval_one.sub continuous_const))).sub
                (continuous_const.mul (continuous_eval_zero.sub continuous_const))).div_const det
            have hU_open : IsOpen U :=
              (isOpen_lt continuous_const hB₁_cont).inter
                ((isOpen_lt continuous_const hB₂_cont).inter
                  (isOpen_lt (hB₁_cont.add hB₂_cont) continuous_const))
            have hU_sub : U ⊆ P := fun x ⟨hb1, hb2, hbsum⟩ ↦ by
              have hx_comb : x = (1 - B₁ x - B₂ x) • v + B₁ x • y₀ + B₂ x • z₁ := by
                apply ext_vec2 <;>
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, B₁, B₂]
                · apply mul_right_cancel₀ hdet_pos.ne'
                  have hd0 : d₁ 0 = z₁ 0 - v 0 := rfl
                  have hd1 : d₁ 1 = z₁ 1 - v 1 := rfl
                  have hu0 : u 0 = y₀ 0 - v 0 := rfl
                  have hu1 : u 1 = y₀ 1 - v 1 := rfl
                  have hdet_def : det = u 0 * d₁ 1 - u 1 * d₁ 0 := rfl
                  field_simp [hdet_pos.ne']
                  rw [hdet_def, hd0, hd1, hu0, hu1]; ring
                · apply mul_right_cancel₀ hdet_pos.ne'
                  have hd0 : d₁ 0 = z₁ 0 - v 0 := rfl
                  have hd1 : d₁ 1 = z₁ 1 - v 1 := rfl
                  have hu0 : u 0 = y₀ 0 - v 0 := rfl
                  have hu1 : u 1 = y₀ 1 - v 1 := rfl
                  have hdet_def : det = u 0 * d₁ 1 - u 1 * d₁ 0 := rfl
                  field_simp [hdet_pos.ne']
                  rw [hdet_def, hd0, hd1, hu0, hu1]; ring
              rw [hx_comb]
              have hcyz : (B₁ x / (B₁ x + B₂ x)) • y₀ + (B₂ x / (B₁ x + B₂ x)) • z₁ ∈ P :=
                hP hy₀_mem hz₁_mem (div_nonneg hb1.le (by linarith))
                  (div_nonneg hb2.le (by linarith))
                  (by rw [← add_div, div_self (by linarith)])
              have hcv := hP hv_mem hcyz (a := 1 - B₁ x - B₂ x) (b := B₁ x + B₂ x)
                (by linarith) (by linarith) (by ring)
              have hreassemble : (1 - B₁ x - B₂ x) • v + (B₁ x + B₂ x) •
                  ((B₁ x / (B₁ x + B₂ x)) • y₀ + (B₂ x / (B₁ x + B₂ x)) • z₁) =
                  (1 - B₁ x - B₂ x) • v + B₁ x • y₀ + B₂ x • z₁ := by
                have hsum_ne : B₁ x + B₂ x ≠ 0 := by linarith
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_ne,
                  mul_div_cancel₀ _ hsum_ne, add_assoc]
              rwa [hreassemble] at hcv
            let x_c : EuclideanSpace ℝ (Fin 2) :=
              (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • y₀ + (1 / 3 : ℝ) • z₁
            have hxc0 : x_c 0 = 1 / 3 * v 0 + 1 / 3 * y₀ 0 + 1 / 3 * z₁ 0 := rfl
            have hxc1 : x_c 1 = 1 / 3 * v 1 + 1 / 3 * y₀ 1 + 1 / 3 * z₁ 1 := rfl
            have hxc_U : x_c ∈ U := by
              have hb1 : B₁ x_c = 1 / 3 := by
                dsimp [B₁]
                rw [hxc0, hxc1]
                have hd0 : d₁ 0 = z₁ 0 - v 0 := rfl
                have hd1 : d₁ 1 = z₁ 1 - v 1 := rfl
                have hu0 : u 0 = y₀ 0 - v 0 := rfl
                have hu1 : u 1 = y₀ 1 - v 1 := rfl
                have hdet_def : det = u 0 * d₁ 1 - u 1 * d₁ 0 := rfl
                rw [div_eq_iff hdet_pos.ne', hdet_def, hd0, hd1, hu0, hu1]; ring
              have hb2 : B₂ x_c = 1 / 3 := by
                dsimp [B₂]
                rw [hxc0, hxc1]
                have hd0 : d₁ 0 = z₁ 0 - v 0 := rfl
                have hd1 : d₁ 1 = z₁ 1 - v 1 := rfl
                have hu0 : u 0 = y₀ 0 - v 0 := rfl
                have hu1 : u 1 = y₀ 1 - v 1 := rfl
                have hdet_def : det = u 0 * d₁ 1 - u 1 * d₁ 0 := rfl
                rw [div_eq_iff hdet_pos.ne', hdet_def, hd0, hd1, hu0, hu1]; ring
              exact ⟨by rw [hb1]; norm_num, by rw [hb2]; norm_num, by rw [hb1, hb2]; norm_num⟩
            exact ⟨x_c, interior_maximal hU_sub hU_open hxc_U⟩
          · push Not at hneg_pt
            refine ⟨-w, neg_ne_zero.mpr hw_ne, mem_convexNormalCone_iff.mpr ⟨hv_mem, fun y hy ↦ ?_⟩⟩
            rw [inner_neg_left]
            linarith [hneg_pt y hy]
        · push Not at hpos_pt
          exact ⟨w, hw_ne, mem_convexNormalCone_iff.mpr ⟨hv_mem, hpos_pt⟩⟩
  obtain ⟨w, hw_ne, hw_mem⟩ := hex_ray
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  intro hbnd
  obtain ⟨R, hR⟩ := hbnd.subset_closedBall 0
  let c : ℝ := (max R 0 + 1) / ‖w‖
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) hnorm_pos.le
  have hc_mem : c • w ∈ convexNormalCone P v := smul_mem_convexNormalCone hc_nn hw_mem
  have hc_ball := mem_closedBall_zero_iff.mp (hR hc_mem)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn] at hc_ball
  have hcmul : c * ‖w‖ = max R 0 + 1 := div_mul_cancel₀ _ hnorm_pos.ne'
  have hR_le : R ≤ max R 0 := le_max_left R 0
  linarith

private lemma isConvexPolyhedron_and_unbounded_grad_add_convexNormalCone
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hg : ConvexOn ℝ Set.univ g) (hgrad : ∀ x, HasGradientAt g (grad_fn x) x)
    (hP : Convex ℝ P) (hv : v ∈ extremePoints ℝ P) :
    TauCeti.IsConvexPolyhedron
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (g x : EReal) + charIndicator P x) v) ∧
      ¬ Bornology.IsBounded
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (g x : EReal) + charIndicator P x) v) := by
  rw [subdifferential_convex_differentiable_add_charIndicator_eq hg hgrad hP hv.1]
  have hpoly_N : TauCeti.IsConvexPolyhedron (convexNormalCone P v) :=
    isConvexPolyhedron_of_closed_convexCone_fin2 (isClosed_convexNormalCone P v)
      (convex_convexNormalCone P v) (zero_mem_convexNormalCone hv.1)
      fun c hc s hs ↦ smul_mem_convexNormalCone hc hs
  refine ⟨?_, ?_⟩
  · rw [convex_sub_translate_eq (grad_fn v) (convexNormalCone P v)]
    exact hpoly_N.preimage _
  · intro hbnd
    have hbnd_N : Bornology.IsBounded (convexNormalCone P v) := by
      have heq_N : convexNormalCone P v =
          (fun s ↦ -grad_fn v + s) '' ((fun n ↦ grad_fn v + n) '' convexNormalCone P v) := by
        ext n; simp
      rw [heq_N]
      exact (isometry_add_left (-grad_fn v)).lipschitzWith.isBounded_image hbnd
    exact not_isBounded_convexNormalCone_of_mem_extremePoints hP hv hbnd_N

/-- **Vertex subdifferential polyhedrality and unboundedness**: for any
parabolic function `q_p`, any convex planar set `P` (including every convex parabolic region or the
convex hull of a nonconvex piece), and any extreme point (vertex) `v ∈ extremePoints ℝ P`, the
subdifferential `∂(q_p + charIndicator P)(v)` is an unbounded convex polyhedron. -/
theorem isConvexPolyhedron_and_unbounded_subdifferential_vertex
    {q_p : EuclideanSpace ℝ (Fin 2) → ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hq : IsParabolicFun q_p) (hP : Convex ℝ P) (hv : v ∈ extremePoints ℝ P) :
    TauCeti.IsConvexPolyhedron
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (q_p x : EReal) + charIndicator P x) v) ∧
      ¬ Bornology.IsBounded
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (q_p x : EReal) + charIndicator P x) v) := by
  obtain ⟨a, b, c, d, e, f₀, ha, hc, hdisc, rfl⟩ := isParabolicFun_iff.mp hq
  exact isConvexPolyhedron_and_unbounded_grad_add_convexNormalCone
    (convexOn_univ_planarQuad_of_disc_eq_zero ha.le hc.le hdisc d e f₀)
    (hasGradientAt_planarQuad a b c d e f₀) hP hv

/-- **Affine vertex subdifferential polyhedrality and unboundedness** (Remark on line 388): for any
affine planar function `l`, any convex planar set `P`, and any vertex `v ∈ extremePoints ℝ P`, the
subdifferential `∂(l + charIndicator P)(v)` is an unbounded convex polyhedron. -/
theorem isConvexPolyhedron_and_unbounded_subdifferential_vertex_affine
    {l : EuclideanSpace ℝ (Fin 2) → ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hl : IsAffinePlanarFun l) (hP : Convex ℝ P) (hv : v ∈ extremePoints ℝ P) :
    TauCeti.IsConvexPolyhedron
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (l x : EReal) + charIndicator P x) v) ∧
      ¬ Bornology.IsBounded
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (l x : EReal) + charIndicator P x) v) := by
  obtain ⟨d, e, f₀, rfl⟩ := isAffinePlanarFun_iff.mp hl
  exact isConvexPolyhedron_and_unbounded_grad_add_convexNormalCone
    (convexOn_univ_planarQuad_of_disc_eq_zero le_rfl le_rfl (by ring) d e f₀)
    (hasGradientAt_planarQuad 0 0 0 d e f₀) hP hv

/-- Unbounded nonconvex parabolic region
$\{x \in \mathbb{R}^2 \mid -x_0 \le 0,\; -x_1 \le 0,\; -x_0^2 + x_1 \le 0\}$
used to show that `Convex ℝ P` cannot be omitted from `\label{Prop-2}`. -/
def nonconvParabolicP : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -x 0 ≤ 0 ∧ -x 1 ≤ 0 ∧ -(x 0) ^ 2 + x 1 ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2609_19343.nonconvParabolicP`. -/
theorem nonconvParabolicP_def :
    nonconvParabolicP =
      {x : EuclideanSpace ℝ (Fin 2) | -x 0 ≤ 0 ∧ -x 1 ≤ 0 ∧ -(x 0) ^ 2 + x 1 ≤ 0} := (rfl)

/-- Membership characterization for `Papers.arxiv_2609_19343.nonconvParabolicP`. -/
@[simp, grind =]
theorem mem_nonconvParabolicP_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonconvParabolicP ↔ -x 0 ≤ 0 ∧ -x 1 ≤ 0 ∧ -(x 0) ^ 2 + x 1 ≤ 0 := Iff.rfl

/-- `nonconvParabolicP` is a parabolic region in `ℝ²`. -/
theorem isParabolicRegion_nonconvParabolicP : IsParabolicRegion nonconvParabolicP := by
  rw [isParabolicRegion_iff]
  let a : Fin 3 → ℝ := ![0, 0, -1]
  let b : Fin 3 → ℝ := ![0, 0, 0]
  let c : Fin 3 → ℝ := ![0, 0, 0]
  let d : Fin 3 → ℝ := ![-1, 0, 0]
  let e : Fin 3 → ℝ := ![0, -1, 1]
  let f₀ : Fin 3 → ℝ := ![0, 0, 0]
  refine ⟨3, a, b, c, d, e, f₀, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [d]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [e])))))
    · exact Or.inl (by norm_num [a])
  · fin_cases i <;> simp [a, b, c]
  · ext x
    simp only [mem_nonconvParabolicP_iff, Set.mem_ofPred_eq, planarQuad_apply, a, b, c, d, e, f₀]
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      change (0 : ℝ) * x 0 ^ 2 + 0 * x 0 * x 1 + 0 * x 1 ^ 2 + (-1) * x 0 + 0 * x 1 + 0 ≤ 0 at h0
      change (0 : ℝ) * x 0 ^ 2 + 0 * x 0 * x 1 + 0 * x 1 ^ 2 + 0 * x 0 + (-1) * x 1 + 0 ≤ 0 at h1
      change (-1 : ℝ) * x 0 ^ 2 + 0 * x 0 * x 1 + 0 * x 1 ^ 2 + 0 * x 0 + 1 * x 1 + 0 ≤ 0 at h2
      refine ⟨by linarith, by linarith, by linarith⟩

/-- `nonconvParabolicP` is unbounded in `ℝ²`. -/
theorem not_isBounded_nonconvParabolicP : ¬ Bornology.IsBounded nonconvParabolicP := by
  intro hbnd
  obtain ⟨R, hR⟩ := hbnd.subset_closedBall 0
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by positivity
  have hmem : vec2 t 0 ∈ nonconvParabolicP := by
    rw [mem_nonconvParabolicP_iff, vec2_zero, vec2_one]
    exact ⟨by linarith, by norm_num, by nlinarith⟩
  have hball := mem_closedBall_zero_iff.mp (hR hmem)
  have hnorm : ‖vec2 t 0‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [vec2_zero, vec2_one, Real.norm_eq_abs, abs_of_pos ht_pos, abs_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq ht_pos.le]
  have hR_le : R ≤ max R 0 := le_max_left R 0
  linarith

/-- The origin `0` is an extreme point of `nonconvParabolicP`. -/
theorem zero_mem_extremePoints_nonconvParabolicP :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ extremePoints ℝ nonconvParabolicP := by
  refine mem_extremePoints_iff_left.mpr ⟨by simp [mem_nonconvParabolicP_iff], ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, -, hcomb⟩
  rw [mem_nonconvParabolicP_iff] at hx hy
  have hc0 : a * x 0 + b * y 0 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hcomb
    simpa using this
  have hc1 : a * x 1 + b * y 1 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hcomb
    simpa using this
  have hx0 : x 0 = 0 := by
    have hax : a * x 0 = 0 := by nlinarith [hx.1, hy.1]
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  have hx1 : x 1 = 0 := by
    have hax : a * x 1 = 0 := by nlinarith [hx.2.1, hy.2.1]
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  exact ext_vec2 hx0 hx1

/-- The quadratic $(x_0 + x_1)^2$ is a parabolic function (`IsParabolicFun`). -/
theorem isParabolicFun_sq_add :
    IsParabolicFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1) ^ 2) := by
  rw [isParabolicFun_iff]
  refine ⟨1, 2, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  ext x; rw [planarQuad_apply]; ring

/-- **Nonconvex parabolic-region counterexample for `\label{Prop-2}`**: at the extreme point `0` of
the unbounded parabolic region `nonconvParabolicP` with parabolic objective $(x_0 + x_1)^2$, the
global subdifferential is **not** a convex polyhedron. -/
theorem not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion :
    ¬ TauCeti.IsConvexPolyhedron
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (((x 0 + x 1) ^ 2 : ℝ) : EReal) + charIndicator nonconvParabolicP x) 0) := by
  classical
  set S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun x ↦ (((x 0 + x 1) ^ 2 : ℝ) : EReal) + charIndicator nonconvParabolicP x) 0
  have hmem_S : ∀ s : EuclideanSpace ℝ (Fin 2),
      s ∈ S ↔ ∀ x ∈ nonconvParabolicP, s 0 * x 0 + s 1 * x 1 ≤ (x 0 + x 1) ^ 2 := fun s ↦ by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonconvParabolicP := by simp
    rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem h0_mem, add_zero]
    simp only [PiLp.zero_apply, add_zero, zero_pow (by decide : 2 ≠ 0), EReal.coe_zero,
      zero_add, sub_zero, innerₗ_apply_apply, inner_vec2]
    constructor
    · rintro ⟨-, -, hs⟩ x hx
      have h := hs x
      rw [charIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff] at h
      linarith
    · intro hs
      refine ⟨by simp, by simp, fun x ↦ ?_⟩
      by_cases hx : x ∈ nonconvParabolicP
      · rw [charIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
        linarith [hs x hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hcurve_mem : ∀ t : ℝ, 0 ≤ t → vec2 (-2 * t ^ 2) (1 + 2 * t) ∈ S := fun t ht ↦ by
    rw [hmem_S, vec2_zero, vec2_one]
    intro x hx
    rw [mem_nonconvParabolicP_iff] at hx
    have hx0_nn : 0 ≤ x 0 := by linarith [hx.1]
    have hx1_nn : 0 ≤ x 1 := by linarith [hx.2.1]
    have hx1_le : x 1 ≤ (x 0) ^ 2 := by linarith [hx.2.2]
    have hstep2 : 2 * t * x 1 ≤ 2 * x 0 * x 1 + 2 * t ^ 2 * x 0 := by
      rcases le_or_gt t (x 0) with htx | hxt
      · have h1 : 2 * t * x 1 ≤ 2 * x 0 * x 1 := by nlinarith
        have h2 : 0 ≤ 2 * t ^ 2 * x 0 := by positivity
        linarith
      · have h1 : (x 0) ^ 2 ≤ t * x 0 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hxt.le hx0_nn
        have h2 : x 1 ≤ t * x 0 := hx1_le.trans h1
        have h3 : 2 * t * x 1 ≤ 2 * t ^ 2 * x 0 := by nlinarith
        have h4 : 0 ≤ 2 * x 0 * x 1 := by positivity
        linarith
    have hsq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    nlinarith
  intro hpoly
  obtain ⟨k, g, hS⟩ := TauCeti.isConvexPolyhedron_iff.mp hpoly
  have hval : ∀ (i : Fin k) (u v : ℝ),
      g i (vec2 u v) =
        (g i).contLinear (vec2 1 0) * u + (g i).contLinear (vec2 0 1) * v + g i 0 := by
    intro i u v
    have hvec : vec2 u v = u • vec2 1 0 + v • vec2 0 1 := ext_vec2 (by simp) (by simp)
    have hlin := (g i).contLinear_apply_vsub (vec2 u v) 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub, eq_sub_iff_add_eq] at hlin
    rw [← hlin]
    conv_lhs => rw [hvec]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  let a : Fin k → ℝ := fun i ↦ (g i).contLinear (vec2 1 0)
  let b : Fin k → ℝ := fun i ↦ (g i).contLinear (vec2 0 1)
  let c : Fin k → ℝ := fun i ↦ g i 0
  have hquad : ∀ (i : Fin k) (r : ℝ), 0 ≤ r →
      -2 * a i * r ^ 2 + 2 * b i * r + (b i + c i) ≤ 0 := fun i r hr ↦ by
    have hm := hcurve_mem r hr
    rw [hS, Set.mem_ofPred_eq] at hm
    have hi := hm i
    rw [hval i (-2 * r ^ 2) (1 + 2 * r)] at hi
    dsimp only [a, b, c]
    linarith
  have hbc : ∀ i : Fin k, b i + c i ≤ 0 := fun i ↦ by simpa using hquad i 0 le_rfl
  have hfin : ∀ s : Finset (Fin k), ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i ∈ s, b i * (1 + ε) + c i ≤ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert i s _ ih =>
      obtain ⟨ε₀, hε₀_pos, hε₀_le, his⟩ := ih
      by_cases hbc_eq : b i + c i = 0
      · have hb_le : b i ≤ 0 := by
          by_contra hbp
          push Not at hbp
          let r : ℝ := min 1 (b i / (2 * (|a i| + 1)))
          have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hbp (by positivity))
          have hr_le : r ≤ b i / (2 * (|a i| + 1)) := min_le_right _ _
          have ha_le : a i ≤ |a i| + 1 := by linarith [le_abs_self (a i)]
          have har : 2 * a i * r ≤ b i := by
            calc 2 * a i * r ≤ 2 * (|a i| + 1) * r := by nlinarith
              _ ≤ 2 * (|a i| + 1) * (b i / (2 * (|a i| + 1))) :=
                  mul_le_mul_of_nonneg_left hr_le (by positivity)
              _ = b i := mul_div_cancel₀ (b i) (by positivity)
          have hq := hquad i r hr_pos.le
          rw [hbc_eq, add_zero] at hq
          have hq1 : 0 < r * b i := mul_pos hr_pos hbp
          nlinarith
        refine ⟨ε₀, hε₀_pos, hε₀_le, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · nlinarith
        · exact his j hjs
      · have hbc_lt : b i + c i < 0 := lt_of_le_of_ne (hbc i) hbc_eq
        let δ : ℝ := -(b i + c i) / (|b i| + 1)
        have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
        let ε : ℝ := min ε₀ δ
        have hε_pos : 0 < ε := lt_min hε₀_pos hδ_pos
        have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
        have hε_le_δ : ε ≤ δ := min_le_right _ _
        refine ⟨ε, hε_pos, hε_le_ε₀.trans hε₀_le, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · have habs : b j * ε ≤ (|b j| + 1) * δ := by
            have h1 : b j ≤ |b j| + 1 := by linarith [le_abs_self (b j)]
            calc b j * ε ≤ (|b j| + 1) * ε := by nlinarith
              _ ≤ (|b j| + 1) * δ := mul_le_mul_of_nonneg_left hε_le_δ (by positivity)
          have hδ_eq : (|b j| + 1) * δ = -(b j + c j) := mul_div_cancel₀ _ (by positivity)
          linarith
        · have hjs' := his j hjs
          have hbcj := hbc j
          by_cases hbj : b j ≤ 0
          · nlinarith
          · push Not at hbj; nlinarith
  obtain ⟨ε, hε_pos, hε_le, hε_mem⟩ := hfin Finset.univ
  have hmem_pt : vec2 0 (1 + ε) ∈ S := by
    rw [hS, Set.mem_ofPred_eq]
    intro i
    rw [hval i 0 (1 + ε)]
    have hi := hε_mem i (Finset.mem_univ i)
    dsimp only [a, b, c] at hi
    linarith
  rw [hmem_S] at hmem_pt
  let r : ℝ := ε / 4
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hx_mem : vec2 r (r ^ 2) ∈ nonconvParabolicP := by
    rw [mem_nonconvParabolicP_iff, vec2_zero, vec2_one]
    exact ⟨by linarith, by linarith [sq_nonneg r], by linarith⟩
  have hcontra := hmem_pt (vec2 r (r ^ 2)) hx_mem
  simp only [vec2_zero, vec2_one] at hcontra
  have hgap : (r + r ^ 2) ^ 2 < (1 + ε) * r ^ 2 := by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hcoeff : (1 + r) ^ 2 < 1 + ε := by dsimp only [r]; nlinarith
    calc (r + r ^ 2) ^ 2 = (1 + r) ^ 2 * r ^ 2 := by ring
      _ < (1 + ε) * r ^ 2 := mul_lt_mul_of_pos_right hcoeff hr2_pos
  linarith

end VertexSubdifferential

end Papers.arxiv_2609_19343
