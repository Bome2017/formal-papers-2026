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

public import Papers.arxiv_2609_19343.SubdifferentialDomain
public import Papers.arxiv_2609_19343.TwoConvexAndConjugates

/-!
# Vertex Non-Vacuity and Linear-Edge Subdifferentials (`\label{Prop-2}` to `\label{Cor-2}`)

Formalizes Section 4 (`\label{s:dom}`, lines 360–479) of Tanmaya Karmarkar and Yves Lucet,
*"Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time"*,
`arXiv:2609.19343v1` (`biconjugate.tex`):

- **Joint non-vacuity and Piece 1 vertex example**: `nonnegQuadrant` witness
  satisfying all standing hypotheses of Proposition 2 (`prop2_joint_nonvacuity`,
  `prop2_affine_joint_nonvacuity`), and exact normal cone and vertex subdifferential for Piece 1 of
  Example 1 (`piece1ExampleRegion`, `convexNormalCone_piece1ExampleRegion_zero`,
  `subdifferential_piece1ExampleRegion_zero`) together with clarification of the pre-shift cone and
  pasted inequality typos (`not_mem_convexNormalCone_piece1ExampleRegion_vec2_1_0`,
  `zero_mem_interior_pastedExampleP1`).
- **Linear edge with linear function**: singleton subdifferential of an affine
  function on any nonempty edge (`subdifferential_affinePlanar_eq_singleton`), contrasted with the
  full orthogonal line subdifferential when restricted by `charIndicator`
  (`subdifferential_affinePlanar_add_charIndicator_line_eq`).
- **Linear edge with parabolic function**:
  exact normal cone and ray subdifferential at any interior point of a linear boundary edge
  (`convexNormalCone_linearBoundary_eq_ray`, `subdifferential_parabolic_linearBoundary_eq_ray`),
  Minkowski-sum containment and polyhedrality (`prop3_union_subset_minkowski_halfplane`,
  `isConvexPolyhedron_prop3_minkowski_sum`), strictness at a single point
  (`subdifferential_halfplane_zero_ne_prop3_formula`), single-ray subdifferential on parallel
  edges of Type 3 pieces including Piece 5 of Example 1 (`isParabolicFun_bilinearEdgeConjParabolic`,
  `cor2_gradient_line_equation`, `cor2_parallel_edge_subdifferential_eq_single_ray`,
  `piece5ExampleRegion`, `subdifferential_piece5ExampleRegion_ray`, `grad_piece5_at_ray_eq_zero`),
  and Section 3 Type 2 / Type 3 piece witnesses (`isConjugatePieceType2_piece1Example`,
  `isConjugatePieceType3_piece5Example`).

## Main declarations

- `Papers.arxiv_2609_19343.nonnegQuadrant`, `Papers.arxiv_2609_19343.prop2_joint_nonvacuity`,
  `Papers.arxiv_2609_19343.prop2_affine_joint_nonvacuity`,
  `Papers.arxiv_2609_19343.piece1ExampleRegion`,
  `Papers.arxiv_2609_19343.convexNormalCone_piece1ExampleRegion_zero`,
  `Papers.arxiv_2609_19343.subdifferential_piece1ExampleRegion_zero`,
  `Papers.arxiv_2609_19343.not_mem_convexNormalCone_piece1ExampleRegion_vec2_1_0`,
  `Papers.arxiv_2609_19343.zero_mem_interior_pastedExampleP1`,
  `Papers.arxiv_2609_19343.isConjugatePieceType2_piece1Example`.
- `Papers.arxiv_2609_19343.subdifferential_affinePlanar_eq_singleton`,
  `Papers.arxiv_2609_19343.subdifferential_affinePlanar_add_charIndicator_line_eq`.
- `Papers.arxiv_2609_19343.convexNormalCone_linearBoundary_eq_ray`,
  `Papers.arxiv_2609_19343.subdifferential_parabolic_linearBoundary_eq_ray`,
  `Papers.arxiv_2609_19343.prop3_union_subset_minkowski_halfplane`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_prop3_minkowski_sum`,
  `Papers.arxiv_2609_19343.subdifferential_halfplane_zero_ne_prop3_formula`.
- `Papers.arxiv_2609_19343.isParabolicFun_bilinearEdgeConjParabolic`,
  `Papers.arxiv_2609_19343.cor2_gradient_line_equation`,
  `Papers.arxiv_2609_19343.cor2_parallel_edge_subdifferential_eq_single_ray`,
  `Papers.arxiv_2609_19343.piece5ExampleRegion`,
  `Papers.arxiv_2609_19343.isParabolicRegion_piece5ExampleRegion`,
  `Papers.arxiv_2609_19343.isConjugatePieceType3_piece5Example`,
  `Papers.arxiv_2609_19343.subdifferential_piece5ExampleRegion_ray`,
  `Papers.arxiv_2609_19343.grad_piece5_at_ray_eq_zero`.

## Source correspondence

Anchored to Section 4 (`\label{s:dom}`, lines 360–479) of
`biconjugate.tex` (`arXiv:2609.19343v1`).

## Formalization Notes

- In Example on line 395 of `arXiv:2609.19343v1`, the normal cone of Piece 1 at `(0, 0)` is
  `{s | s 1 ≤ 0 ∧ s 0 - s 1 ≤ 0}`, whereas `s 0 - s 1 ≤ 2` is the shifted subdifferential
  `∂(2 x 0 + δ_{P_1})(0)` (`not_mem_convexNormalCone_piece1ExampleRegion_vec2_1_0`). Moreover, the
  explicit inequality system pasted in lines 393, 476, and 522 comes from the shifted Example 2
  parabolic boundary and puts `(0, 0)` strictly in its interior
  (`zero_mem_interior_pastedExampleP1`).
- In `\label{Prop-3}` (lines 436 & 453), at a single interior edge point `x` the subdifferential is
  strictly a ray inside the Minkowski sum (`subdifferential_halfplane_zero_ne_prop3_formula`),
  which is a line or closed halfplane (`isConvexPolyhedron_prop3_minkowski_sum`).
- In `\label{Cor-2}` (line 470), substituting `(a, b, d, e)` into `b s̄₀ - 2a s̄₁ - bd + 2ae = 0`
  yields `m s̄₀ - s̄₁ + q = 0` rather than `m s̄₀ - s̄₁ + q / (2m) = 0`
  (`cor2_gradient_line_equation`), and in the Example on line 477 `∇f = (1/2)(s₁ - s₂)` should be
  `(1/2)(x₁ + x₂, x₁ + x₂)`, which vanishes along `x₀ + x₁ = 0` (`grad_piece5_at_ray_eq_zero`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis
open scoped RealInnerProductSpace Pointwise

private noncomputable def affPlanar (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affPlanar_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affPlanar a b c x = a * x 0 + b * x 1 + c := rfl

/-! ### 1. Proposition 2 Joint Non-Vacuity & Piece 1 Vertex Example (lines 360–396) -/

section Prop2Examples

/-- The nonnegative quadrant $\{x \in \mathbb{R}^2 \mid 0 \le x_0 \land 0 \le x_1\}$. -/
def nonnegQuadrant : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

theorem nonnegQuadrant_def :
    nonnegQuadrant = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := (rfl)

@[simp, grind =]
theorem mem_nonnegQuadrant_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegQuadrant ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- `nonnegQuadrant` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_nonnegQuadrant : TauCeti.IsConvexPolyhedron nonnegQuadrant := by
  let g : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affPlanar (-1) 0 0, affPlanar 0 (-1) 0]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_nonnegQuadrant_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, g,
    Matrix.cons_val_zero, Matrix.cons_val_one, affPlanar_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `nonnegQuadrant` is a parabolic region (`IsParabolicRegion`). -/
theorem isParabolicRegion_nonnegQuadrant : IsParabolicRegion nonnegQuadrant :=
  isParabolicRegion_of_isConvexPolyhedron isConvexPolyhedron_nonnegQuadrant

/-- `nonnegQuadrant` is unbounded. -/
theorem not_isBounded_nonnegQuadrant : ¬ Bornology.IsBounded nonnegQuadrant := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by positivity
  have hmem : vec2 t 0 ∈ nonnegQuadrant := by simp [mem_nonnegQuadrant_iff, ht_pos.le]
  have hball := mem_closedBall_zero_iff.mp (hR hmem)
  have hnorm : ‖vec2 t 0‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [vec2_zero, vec2_one, Real.norm_eq_abs, abs_of_pos ht_pos, abs_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq ht_pos.le]
  linarith [le_max_left R 0]

/-- `0` is an extreme point of `nonnegQuadrant`. -/
theorem zero_mem_extremePoints_nonnegQuadrant :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ extremePoints ℝ nonnegQuadrant := by
  refine mem_extremePoints_iff_left.mpr ⟨by simp [mem_nonnegQuadrant_iff], ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, -, hcomb⟩
  rw [mem_nonnegQuadrant_iff] at hx hy
  have hc0 : a * x 0 + b * y 0 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hcomb
  have hc1 : a * x 1 + b * y 1 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hcomb
  have hx0 : x 0 = 0 := (mul_eq_zero.mp (by nlinarith [hx.1, hy.1])).resolve_left ha.ne'
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (by nlinarith [hx.2, hy.2])).resolve_left ha.ne'
  exact ext_vec2 hx0 hx1

/-- Joint standing-hypothesis non-vacuity witness for `\label{Prop-2}` on a genuine unbounded
convex parabolic region and nontrivial parabolic function $(x_0 + x_1)^2$. -/
theorem prop2_joint_nonvacuity :
    ∃ (q_p : EuclideanSpace ℝ (Fin 2) → ℝ) (P : Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2)),
      IsParabolicFun q_p ∧ IsParabolicRegion P ∧ Convex ℝ P ∧
        ¬ Bornology.IsBounded P ∧ v ∈ extremePoints ℝ P :=
  ⟨fun x ↦ (x 0 + x 1) ^ 2, nonnegQuadrant, 0, isParabolicFun_sq_add,
    isParabolicRegion_nonnegQuadrant, isConvexPolyhedron_nonnegQuadrant.convex,
    not_isBounded_nonnegQuadrant, zero_mem_extremePoints_nonnegQuadrant⟩

/-- Joint standing-hypothesis non-vacuity witness for the affine specialization of `\label{Prop-2}`
with $l(x) = 2 x_0$ on `nonnegQuadrant` at $0$. -/
theorem prop2_affine_joint_nonvacuity :
    ∃ (l : EuclideanSpace ℝ (Fin 2) → ℝ) (P : Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2)),
      IsAffinePlanarFun l ∧ IsParabolicRegion P ∧ Convex ℝ P ∧
        ¬ Bornology.IsBounded P ∧ v ∈ extremePoints ℝ P :=
  ⟨fun x ↦ 2 * x 0, nonnegQuadrant, 0,
    isAffinePlanarFun_iff.mpr ⟨2, 0, 0, by ext x; simp [planarQuad_apply]⟩,
    isParabolicRegion_nonnegQuadrant, isConvexPolyhedron_nonnegQuadrant.convex,
    not_isBounded_nonnegQuadrant, zero_mem_extremePoints_nonnegQuadrant⟩

/-- Piece 1 parabolic region from Example 1 (`\label{ex1}`, line 669; referenced in line 392):
$\{s \in \mathbb{R}^2 \mid -s_0 - s_1 \le 0 \land s_0 + s_1 - 2 \le 0 \land
  (s_0 + s_1)^2 - 8 s_0 \le 0\}$. -/
def piece1ExampleRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ (s 0 + s 1) ^ 2 - 8 * s 0 ≤ 0}

theorem piece1ExampleRegion_def : piece1ExampleRegion =
    {s : EuclideanSpace ℝ (Fin 2) |
      -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ (s 0 + s 1) ^ 2 - 8 * s 0 ≤ 0} := (rfl)

@[simp, grind =]
theorem mem_piece1ExampleRegion_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ piece1ExampleRegion ↔
      -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ (s 0 + s 1) ^ 2 - 8 * s 0 ≤ 0 := Iff.rfl

/-- `piece1ExampleRegion` is convex in $\mathbb{R}^2$. -/
theorem convex_piece1ExampleRegion : Convex ℝ piece1ExampleRegion := by
  intro x hx y hy a b ha hb hab
  rw [mem_piece1ExampleRegion_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : -(a * x 0 + b * y 0) - (a * x 1 + b * y 1) ≤ 0 := by nlinarith [hx.1, hy.1]
  have h2 : a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 2 ≤ 0 := by nlinarith [hx.2.1, hy.2.1]
  have hsq_le : (a * (x 0 + x 1) + b * (y 0 + y 1)) ^ 2 ≤
      a * (x 0 + x 1) ^ 2 + b * (y 0 + y 1) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    have hnn : 0 ≤ a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (x 0 + x 1) ^ 2 + b * (y 0 + y 1) ^ 2 -
        (a * (x 0 + x 1) + b * (y 0 + y 1)) ^ 2 =
        a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by rw [ha1]; ring
    linarith
  have hconv_id : a * x 0 + b * y 0 + (a * x 1 + b * y 1) = a * (x 0 + x 1) + b * (y 0 + y 1) := by
    ring
  refine ⟨h1, h2, ?_⟩
  rw [hconv_id]
  nlinarith [hx.2.2, hy.2.2]

/-- `piece1ExampleRegion` is a parabolic region (`IsParabolicRegion`). -/
theorem isParabolicRegion_piece1ExampleRegion : IsParabolicRegion piece1ExampleRegion := by
  rw [isParabolicRegion_iff]
  let a : Fin 3 → ℝ := ![0, 0, 1]
  let b : Fin 3 → ℝ := ![0, 0, 2]
  let c : Fin 3 → ℝ := ![0, 0, 1]
  let d : Fin 3 → ℝ := ![-1, 1, -8]
  let e : Fin 3 → ℝ := ![-1, 1, 0]
  let f₀ : Fin 3 → ℝ := ![0, -2, 0]
  refine ⟨3, a, b, c, d, e, f₀, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [d]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [d]))))
    · exact Or.inl (by norm_num [a])
  · fin_cases i <;> simp [a, b, c]; norm_num
  · ext s
    simp only [mem_piece1ExampleRegion_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true, planarQuad_apply, a, b, c, d, e, f₀,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩

/-- The origin `0` is an extreme point of `piece1ExampleRegion`. -/
theorem zero_mem_extremePoints_piece1ExampleRegion :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ extremePoints ℝ piece1ExampleRegion := by
  refine mem_extremePoints_iff_left.mpr ⟨by simp [mem_piece1ExampleRegion_iff], ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, -, hcomb⟩
  rw [mem_piece1ExampleRegion_iff] at hx hy
  have hsum_nn_x : 0 ≤ x 0 + x 1 := by linarith [hx.1]
  have hsum_nn_y : 0 ≤ y 0 + y 1 := by linarith [hy.1]
  have hx0_nn : 0 ≤ x 0 := by nlinarith [sq_nonneg (x 0 + x 1), hx.2.2]
  have hy0_nn : 0 ≤ y 0 := by nlinarith [sq_nonneg (y 0 + y 1), hy.2.2]
  have hc0 : a * x 0 + b * y 0 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hcomb
  have hc1 : a * x 1 + b * y 1 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hcomb
  have hcsum : a * (x 0 + x 1) + b * (y 0 + y 1) = 0 := by linarith
  have hx0 : x 0 = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left ha.ne'
  have hxsum : x 0 + x 1 = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left ha.ne'
  exact ext_vec2 (by simp [hx0]) (by simp; linarith)

/-- Exact convex normal cone of `piece1ExampleRegion` at the vertex $0$:
$N_{P_1}(0) = \{s \in \mathbb{R}^2 \mid s_1 \le 0 \land s_0 - s_1 \le 0\}$. -/
theorem convexNormalCone_piece1ExampleRegion_zero :
    convexNormalCone piece1ExampleRegion 0 =
      {s : EuclideanSpace ℝ (Fin 2) | s 1 ≤ 0 ∧ s 0 - s 1 ≤ 0} := by
  ext s
  rw [mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hs⟩
    have hray : vec2 1 (-1) ∈ piece1ExampleRegion := by
      rw [mem_piece1ExampleRegion_iff, vec2_zero, vec2_one]; norm_num
    have h1 := hs (vec2 1 (-1)) hray
    rw [sub_zero, inner_vec2, vec2_zero, vec2_one] at h1
    have hs01 : s 0 - s 1 ≤ 0 := by linarith
    have hs1 : s 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let r : ℝ := min 2 (4 * s 1 / (|s 0 - s 1| + 1))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hr_le2 : r ≤ 2 := min_le_left _ _
      have hr_bd : r ≤ 4 * s 1 / (|s 0 - s 1| + 1) := min_le_right _ _
      let y : EuclideanSpace ℝ (Fin 2) := vec2 (r ^ 2 / 8) (r - r ^ 2 / 8)
      have hy_mem : y ∈ piece1ExampleRegion := by
        rw [mem_piece1ExampleRegion_iff, vec2_zero, vec2_one]
        exact ⟨by linarith, by linarith, by ring_nf; exact le_rfl⟩
      have h2 := hs y hy_mem
      rw [sub_zero, inner_vec2, vec2_zero, vec2_one] at h2
      have hmul : s 1 + (s 0 - s 1) * (r / 8) ≤ 0 := by
        have hstep : r * (s 1 + (s 0 - s 1) * (r / 8)) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hstep hr_pos
      have habs : (s 1 - s 0) * r ≤ (|s 0 - s 1| + 1) * r := by
        have hle : s 1 - s 0 ≤ |s 0 - s 1| + 1 := by
          have := neg_le_abs (s 0 - s 1); linarith
        nlinarith
      have hbd2 : (|s 0 - s 1| + 1) * r ≤ 4 * s 1 := by
        calc (|s 0 - s 1| + 1) * r
            ≤ (|s 0 - s 1| + 1) * (4 * s 1 / (|s 0 - s 1| + 1)) :=
              mul_le_mul_of_nonneg_left hr_bd (by positivity)
          _ = 4 * s 1 := mul_div_cancel₀ _ (by positivity)
      linarith
    exact ⟨hs1, hs01⟩
  · rintro ⟨hs1, hs01⟩
    refine ⟨by simp [mem_piece1ExampleRegion_iff], fun y hy ↦ ?_⟩
    rw [mem_piece1ExampleRegion_iff] at hy
    have hy0_nn : 0 ≤ y 0 := by nlinarith [sq_nonneg (y 0 + y 1), hy.2.2]
    have hysum : 0 ≤ y 0 + y 1 := by linarith [hy.1]
    rw [sub_zero, inner_vec2]
    have hid : s 0 * y 0 + s 1 * y 1 = (s 0 - s 1) * y 0 + s 1 * (y 0 + y 1) := by ring
    rw [hid]
    nlinarith

/-- Concrete Section 3 Type 2 conjugate piece witness: Example 1 Piece 1 (`s ↦ 2 s 0` on
`piece1ExampleRegion`, lines 246 & 669). -/
theorem isConjugatePieceType2_piece1Example :
    IsConjugatePieceType2 (fun s : EuclideanSpace ℝ (Fin 2) ↦ 2 * s 0) piece1ExampleRegion := by
  rw [isConjugatePieceType2_iff]
  refine ⟨isAffinePlanarFun_iff.mpr ⟨2, 0, 0, by ext s; simp [planarQuad_apply]⟩,
    isParabolicRegion_piece1ExampleRegion,
    convex_piece1ExampleRegion, vec2 1 1, 0, 2, 1, 2, 1, -8, 0, 0, ?_, by norm_num,
    Or.inl one_ne_zero, by norm_num, ?_, ?_⟩
  · intro h0
    have h00 : vec2 1 1 0 = 0 := by rw [h0]; rfl
    simp at h00
  · intro x hx y hy a b ha hb hab
    have hconv := convexOn_univ_planarQuad_of_disc_eq_zero (by norm_num) (by norm_num)
      (by norm_num : (2 : ℝ) ^ 2 - 4 * 1 * 1 = 0) (-8) 0 0
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hle
    have hx' : planarQuad 1 2 1 (-8) 0 0 x ≤ 0 := hx
    have hy' : planarQuad 1 2 1 (-8) 0 0 y ≤ 0 := hy
    exact hle.trans (by nlinarith)
  · ext x
    simp only [mem_piece1ExampleRegion_iff, Set.mem_ofPred_eq, inner_vec2, vec2_zero, vec2_one,
      planarQuad_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Subdifferential of `2 x₀ + charIndicator piece1ExampleRegion` at the vertex $0$ (line 395):
$\partial(2 x_0 + \delta_{P_1})(0) = \{s \mid s_1 \le 0 \land s_0 - s_1 \le 2\}$. -/
theorem subdifferential_piece1ExampleRegion_zero :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ ((2 * x 0 : ℝ) : EReal) + charIndicator piece1ExampleRegion x) 0 =
      {s : EuclideanSpace ℝ (Fin 2) | s 1 ≤ 0 ∧ s 0 - s 1 ≤ 2} := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0) = planarQuad 0 0 0 2 0 0 := by
    ext x; rw [planarQuad_apply]; ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ piece1ExampleRegion := by
    simp [mem_piece1ExampleRegion_iff]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0) (vec2 2 0) x := fun x ↦ by
    have hg := hasGradientAt_planarQuad 0 0 0 2 0 0 x
    have hvec : vec2 (2 * 0 * x 0 + 0 * x 1 + 2) (0 * x 0 + 2 * 0 * x 1 + 0) = vec2 2 0 :=
      ext_vec2 (by simp) (by simp)
    rw [hvec, ← hfun] at hg
    exact hg
  have hsub := subdifferential_convex_differentiable_add_charIndicator_eq
    (g := fun x ↦ 2 * x 0) (grad := fun _ ↦ vec2 2 0) (v := (0 : EuclideanSpace ℝ (Fin 2)))
    (hfun ▸ convexOn_univ_planarQuad_of_disc_eq_zero le_rfl le_rfl (by ring) 2 0 0)
    hgrad convex_piece1ExampleRegion h0_mem
  rw [hsub, convexNormalCone_piece1ExampleRegion_zero]
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, ⟨hn1, hn01⟩, rfl⟩
    exact ⟨by simpa using hn1, by simp only [PiLp.add_apply, vec2_zero, vec2_one]; linarith⟩
  · rintro ⟨hs1, hs01⟩
    refine ⟨s - vec2 2 0, ⟨by simpa using hs1,
      by simp only [PiLp.sub_apply, vec2_zero, vec2_one]; linarith⟩, by abel⟩

/-- Counterexample refuting the literal pre-shift normal-cone expression `s 1 ≤ 0 ∧ s 0 - s 1 ≤ 2`
printed in line 395 of `arXiv:2609.19343v1`: `vec2 1 0` satisfies that inequality yet does not
belong to `convexNormalCone piece1ExampleRegion 0`. -/
theorem not_mem_convexNormalCone_piece1ExampleRegion_vec2_1_0 :
    vec2 1 0 ∉ convexNormalCone piece1ExampleRegion 0 := by
  rw [convexNormalCone_piece1ExampleRegion_zero]
  simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one]; norm_num

/-- In the explicit inequality system pasted in line 393 of `arXiv:2609.19343v1`, the origin `0`
lies strictly in its interior, so `0` is not a vertex of that pasted set and the subdifferential
of `2 x₀ + charIndicator P_pasted` at `0` reduces to the singleton `{(2, 0)}`. -/
theorem zero_mem_interior_pastedExampleP1 :
    let P_pasted : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | -x 0 - 2 * x 1 - 4 ≤ 0 ∧ x 0 + 2 * x 1 - 4 ≤ 0 ∧
        48 * x 0 - 56 * x 1 + 4 * x 0 * x 1 + (x 0) ^ 2 + 4 * (x 1) ^ 2 - 184 ≤ 0}
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P_pasted ∧
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ ((2 * x 0 : ℝ) : EReal) + charIndicator P_pasted x) 0 = {vec2 2 0} := by
  intro P_pasted
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | -x 0 - 2 * x 1 - 4 < 0 ∧ x 0 + 2 * x 1 - 4 < 0 ∧
      48 * x 0 - 56 * x 1 + 4 * x 0 * x 1 + (x 0) ^ 2 + 4 * (x 1) ^ 2 - 184 < 0}
  have hU_open : IsOpen U := by
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 - 2 * x 1 - 4) :=
      ((continuous_eval_zero.neg).sub (continuous_const.mul continuous_eval_one)).sub
        continuous_const
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 1 - 4) :=
      (continuous_eval_zero.add (continuous_const.mul continuous_eval_one)).sub
        continuous_const
    have hc3 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        48 * x 0 - 56 * x 1 + 4 * x 0 * x 1 + (x 0) ^ 2 + 4 * (x 1) ^ 2 - 184) := by
      have hq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          48 * x 0 - 56 * x 1 + 4 * x 0 * x 1 + (x 0) ^ 2 + 4 * (x 1) ^ 2 - 184) =
          planarQuad 1 4 4 48 (-56) (-184) := by
        ext x; rw [planarQuad_apply]; ring
      rw [hq]; exact continuous_planarQuad 1 4 4 48 (-56) (-184)
    exact (isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt hc2 continuous_const).inter (isOpen_lt hc3 continuous_const))
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, PiLp.zero_apply]; norm_num
  have hUP : U ⊆ P_pasted := fun x (hx : _ ∧ _ ∧ _) ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P_pasted :=
    interior_maximal hUP hU_open h0U
  refine ⟨hint, ?_⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0) = planarQuad 0 0 0 2 0 0 := by
    ext x; rw [planarQuad_apply]; ring
  have hsub := subdifferential_add_charIndicator_of_mem_interior
    (g := fun x ↦ 2 * x 0)
    (hfun ▸ convexOn_univ_planarQuad_of_disc_eq_zero le_rfl le_rfl (by ring) 2 0 0) hint
  rw [hsub]
  have h0 := subdifferential_planarQuad_eq_singleton (a := 0) (b := 0) (c := 0) 2 0 0 le_rfl le_rfl
    (by ring) (0 : EuclideanSpace ℝ (Fin 2))
  have hfun' : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (planarQuad 0 0 0 2 0 0 z : EReal)) =
      fun z ↦ ((2 * z 0 : ℝ) : EReal) := by
    ext z; congr 1; rw [planarQuad_apply]; ring
  rw [hfun'] at h0
  rw [h0]
  congr 1; exact ext_vec2 (by simp) (by simp)

end Prop2Examples

/-! ### 2. Lemma 1 & Proposition 3: Linear Edges (lines 427–455) -/

section LinearEdges

/-- **Lemma 1 (`\label{Lemma-1}`, lines 427–429)**: for an affine function
`l = planarQuad 0 0 0 d e f₀` and any nonempty set `E` (in particular any linear edge), the global
subdifferential image `⋃ x ∈ E, ∂l(x)` equals the singleton `{vec2 d e}`. -/
theorem subdifferential_affinePlanar_eq_singleton {d e f₀ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : E.Nonempty) :
    (⋃ x ∈ E, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad 0 0 0 d e f₀ z : EReal)) x) = {vec2 d e} := by
  ext s
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, -, hs⟩
    rw [subdifferential_planarQuad_eq_singleton (a := 0) (b := 0) (c := 0) d e f₀ le_rfl le_rfl
      (by ring) x, Set.mem_singleton_iff] at hs
    rw [hs]
    exact ext_vec2 (by simp) (by simp)
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    obtain ⟨x, hx⟩ := hE
    refine ⟨x, hx, ?_⟩
    rw [subdifferential_planarQuad_eq_singleton (a := 0) (b := 0) (c := 0) d e f₀ le_rfl le_rfl
      (by ring) x, Set.mem_singleton_iff, hs]
    exact ext_vec2 (by simp) (by simp)

/-- Contrast for `\label{Lemma-1}`: adding the indicator of a line edge
$L = \{x \mid x_1 = m x_0 + c_0\}$ yields a full orthogonal line rather than a singleton. -/
theorem subdifferential_affinePlanar_add_charIndicator_line_eq (d e f₀ m c₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = m * x 0 + c₀) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad 0 0 0 d e f₀ z : EReal) +
        charIndicator {y : EuclideanSpace ℝ (Fin 2) | y 1 = m * y 0 + c₀} z) x =
      {s : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, s = vec2 d e + t • vec2 (-m) 1} := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 = m * y 0 + c₀}
  have hL : Convex ℝ L := by
    intro u hu v hv a b _ _ hab
    simp only [L, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    calc a * u 1 + b * v 1
        = a * (m * u 0 + c₀) + b * (m * v 0 + c₀) := by rw [hu, hv]
      _ = m * (a * u 0 + b * v 0) + (a + b) * c₀ := by ring
      _ = m * (a * u 0 + b * v 0) + c₀ := by rw [hab, one_mul]
  have hxL : x ∈ L := hx
  have hsub := subdifferential_convex_differentiable_add_charIndicator_eq
    (convexOn_univ_planarQuad_of_disc_eq_zero le_rfl le_rfl (by ring) d e f₀)
    (hasGradientAt_planarQuad 0 0 0 d e f₀) hL hxL
  rw [hsub]
  have hcone : convexNormalCone L x =
      {n : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, n = t • vec2 (-m) 1} := by
    ext n
    rw [mem_convexNormalCone_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hn⟩
      have hy1 : vec2 (x 0 + 1) (m * (x 0 + 1) + c₀) ∈ L := rfl
      have hy2 : vec2 (x 0 - 1) (m * (x 0 - 1) + c₀) ∈ L := rfl
      have h1 := hn _ hy1
      have h2 := hn _ hy2
      rw [inner_vec2, PiLp.sub_apply, PiLp.sub_apply, vec2_zero, vec2_one, hx] at h1 h2
      have hlin : n 0 + m * n 1 = 0 := by linarith
      refine ⟨n 1, ext_vec2 (by simp; linarith) (by simp)⟩
    · rintro ⟨t, rfl⟩
      refine ⟨hxL, fun y hy ↦ ?_⟩
      simp only [L, Set.mem_ofPred_eq] at hy
      rw [inner_vec2]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      rw [hy, hx]
      ring_nf; exact le_rfl
  rw [hcone]
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ext_vec2 (by simp) (by simp)⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t • vec2 (-m) 1, ⟨t, rfl⟩, ext_vec2 (by simp) (by simp)⟩

/-- Exact normal cone at any relative interior point $x$ of a linear boundary edge
$x_1 = m x_0 + c_0$ of a convex set $P \subseteq \{y \mid y_1 - m y_0 - c_0 \le 0\}$ with
nonempty strict side. -/
theorem convexNormalCone_linearBoundary_eq_ray {P : Set (EuclideanSpace ℝ (Fin 2))}
    (m c₀ : ℝ) (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    {x : EuclideanSpace ℝ (Fin 2)} (hxP : x ∈ P) (hx_edge : x 1 = m * x 0 + c₀)
    (hx_ri : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, x + vec2 t (m * t) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    convexNormalCone P x = {s : EuclideanSpace ℝ (Fin 2) | s 0 = -m * s 1 ∧ 0 ≤ s 1} := by
  ext s
  rw [mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hs⟩
    obtain ⟨δ, hδ_pos, hseg⟩ := hx_ri
    have hp : x + vec2 (δ / 2) (m * (δ / 2)) ∈ P :=
      hseg (δ / 2) ⟨by linarith, by linarith⟩
    have hm_pt : x + vec2 (-(δ / 2)) (m * (-(δ / 2))) ∈ P :=
      hseg (-(δ / 2)) ⟨by linarith, by linarith⟩
    have h1 := hs _ hp
    have h2 := hs _ hm_pt
    rw [add_sub_cancel_left, inner_vec2, vec2_zero, vec2_one] at h1 h2
    have hperp : (δ / 2) * (s 0 + m * s 1) = 0 := by linarith
    have hs01 : s 0 = -m * s 1 := by
      have hsum0 := (mul_eq_zero.mp hperp).resolve_left (half_pos hδ_pos).ne'
      linarith
    obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ := hP_int
    have h3 := hs y₀ hy₀_mem
    rw [inner_vec2, PiLp.sub_apply, PiLp.sub_apply, hs01, hx_edge] at h3
    have hid : -m * s 1 * (y₀ 0 - x 0) + s 1 * (y₀ 1 - (m * x 0 + c₀)) =
        s 1 * (y₀ 1 - m * y₀ 0 - c₀) := by ring
    rw [hid] at h3
    exact ⟨hs01, nonneg_of_mul_nonpos_left h3 hy₀_lt⟩
  · rintro ⟨hs01, hs1_nn⟩
    refine ⟨hxP, fun y hy ↦ ?_⟩
    have hy_le := hP_sub hy
    rw [Set.mem_ofPred_eq] at hy_le
    rw [inner_vec2, PiLp.sub_apply, PiLp.sub_apply, hs01, hx_edge]
    have hid : -m * s 1 * (y 0 - x 0) + s 1 * (y 1 - (m * x 0 + c₀)) =
        s 1 * (y 1 - m * y 0 - c₀) := by ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hs1_nn hy_le

/-- **Proposition 3 at a point (`\label{Prop-3}`, line 436)**: at any relative interior point $x$
of a linear boundary edge $x_1 = m x_0 + c_0$ of a convex set
$P \subseteq \{y \mid y_1 - m y_0 - c_0 \le 0\}$ with nonempty strict side,
$\partial(q_p + \delta_P)(x) = \nabla q_p(x) + \{\hat{s} \mid \hat{s}_0 = -m \hat{s}_1,\;
  \hat{s}_1 \ge 0\}$. -/
theorem subdifferential_parabolic_linearBoundary_eq_ray {a b c : ℝ} (d e f₀ m c₀ : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    {x : EuclideanSpace ℝ (Fin 2)} (hxP : x ∈ P) (hx_edge : x 1 = m * x 0 + c₀)
    (hx_ri : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, x + vec2 t (m * t) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z) x =
      {s : EuclideanSpace ℝ (Fin 2) |
        ∃ s_hat : EuclideanSpace ℝ (Fin 2), s_hat 0 = -m * s_hat 1 ∧ 0 ≤ s_hat 1 ∧
          s = vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e) + s_hat} := by
  rw [subdifferential_convex_differentiable_add_charIndicator_eq
    (convexOn_univ_planarQuad_of_disc_eq_zero ha.le hc.le hdisc d e f₀)
    (hasGradientAt_planarQuad a b c d e f₀) hP hxP,
    convexNormalCone_linearBoundary_eq_ray m c₀ hP_sub hxP hx_edge hx_ri hP_int]
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s_hat, ⟨h01, h1⟩, rfl⟩; exact ⟨s_hat, h01, h1, rfl⟩
  · rintro ⟨s_hat, h01, h1, rfl⟩; exact ⟨s_hat, ⟨h01, h1⟩, rfl⟩

/-- The Minkowski sum set from `\label{Prop-3}` (line 436) contains the union of all
subdifferentials along the relative interior of the linear boundary edge. -/
theorem prop3_union_subset_minkowski_halfplane {a b c : ℝ} (d e f₀ m c₀ : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    (⋃ x ∈ {x ∈ P | x 1 = m * x 0 + c₀ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, x + vec2 t (m * t) ∈ P},
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z) x) ⊆
      {s : EuclideanSpace ℝ (Fin 2) |
        ∃ s_bar s_hat : EuclideanSpace ℝ (Fin 2), s = s_bar + s_hat ∧
          b * s_bar 0 - 2 * a * s_bar 1 - b * d + 2 * a * e = 0 ∧
          s_hat 0 = -m * s_hat 1 ∧ 0 ≤ s_hat 1} := by
  refine Set.iUnion₂_subset fun x ⟨hxP, hx_edge, hx_ri⟩ s hs ↦ ?_
  rw [subdifferential_parabolic_linearBoundary_eq_ray d e f₀ m c₀ ha hc hdisc hP hP_sub hxP
    hx_edge hx_ri hP_int] at hs
  rcases hs with ⟨s_hat, h01, h1, rfl⟩
  refine ⟨vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e), s_hat, rfl, ?_, h01, h1⟩
  rw [vec2_zero, vec2_one]
  linear_combination x 1 * hdisc

/-- The Minkowski sum set in `\label{Prop-3}` (line 436) is always a convex polyhedron in
$\mathbb{R}^2$ (a line when $2 a + b m = 0$ and a closed halfplane when $2 a + b m \ne 0$). -/
theorem isConvexPolyhedron_prop3_minkowski_sum {a b d e m : ℝ} (ha : a ≠ 0) :
    TauCeti.IsConvexPolyhedron
      {s : EuclideanSpace ℝ (Fin 2) |
        ∃ s_bar s_hat : EuclideanSpace ℝ (Fin 2), s = s_bar + s_hat ∧
          b * s_bar 0 - 2 * a * s_bar 1 - b * d + 2 * a * e = 0 ∧
          s_hat 0 = -m * s_hat 1 ∧ 0 ≤ s_hat 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {s | ∃ s_bar s_hat : EuclideanSpace ℝ (Fin 2), s = s_bar + s_hat ∧
      b * s_bar 0 - 2 * a * s_bar 1 - b * d + 2 * a * e = 0 ∧
      s_hat 0 = -m * s_hat 1 ∧ 0 ≤ s_hat 1}
  change TauCeti.IsConvexPolyhedron S
  by_cases hpar : 2 * a + b * m = 0
  · have hline : S = {s | inner ℝ (vec2 b (-2 * a)) s - (b * d - 2 * a * e) = 0} := by
      ext s
      simp only [S, Set.mem_ofPred_eq, inner_vec2, vec2_zero, vec2_one]
      constructor
      · rintro ⟨s_bar, s_hat, rfl, hbar, h01, -⟩
        simp only [PiLp.add_apply]
        rw [h01]; linear_combination hbar - s_hat 1 * hpar
      · intro hs
        refine ⟨s, 0, (add_zero s).symm, by linarith, by simp, le_rfl⟩
    rw [hline]
    have hα : vec2 b (-2 * a) ≠ 0 := fun h0 ↦ by
      have h1 : vec2 b (-2 * a) 1 = 0 := by rw [h0]; rfl
      simp only [vec2_one] at h1
      exact ha (by linarith)
    exact IsHyperplane.isConvexPolyhedron
      (isHyperplane_iff.mpr ⟨vec2 b (-2 * a), b * d - 2 * a * e, hα, rfl⟩)
  · have hsign : ∀ s : EuclideanSpace ℝ (Fin 2),
        (∃ s_bar s_hat : EuclideanSpace ℝ (Fin 2), s = s_bar + s_hat ∧
          b * s_bar 0 - 2 * a * s_bar 1 - b * d + 2 * a * e = 0 ∧
          s_hat 0 = -m * s_hat 1 ∧ 0 ≤ s_hat 1) ↔
        0 ≤ (-(b * m + 2 * a)) * (b * s 0 - 2 * a * s 1 - b * d + 2 * a * e) := fun s ↦ by
      constructor
      · rintro ⟨s_bar, s_hat, rfl, hbar, h01, h1⟩
        have heq : b * (s_bar + s_hat) 0 - 2 * a * (s_bar + s_hat) 1 - b * d + 2 * a * e =
            -(b * m + 2 * a) * s_hat 1 := by
          simp only [PiLp.add_apply]; rw [h01]; linear_combination hbar
        rw [heq]
        have hsq : (-(b * m + 2 * a)) * (-(b * m + 2 * a) * s_hat 1) =
            (b * m + 2 * a) ^ 2 * s_hat 1 := by ring
        rw [hsq]
        exact mul_nonneg (sq_nonneg _) h1
      · intro hnn
        let val : ℝ := b * s 0 - 2 * a * s 1 - b * d + 2 * a * e
        let lam : ℝ := -val / (b * m + 2 * a)
        have hden_ne : b * m + 2 * a ≠ 0 := by intro h; apply hpar; linarith
        have hlam_nn : 0 ≤ lam := by
          have h1 : (b * m + 2 * a) ^ 2 * lam = (-(b * m + 2 * a)) * val := by
            dsimp only [lam]; field_simp [hden_ne]
          exact nonneg_of_mul_nonneg_right (h1.symm ▸ hnn) (sq_pos_iff.mpr hden_ne)
        let s_hat : EuclideanSpace ℝ (Fin 2) := vec2 (-m * lam) lam
        refine ⟨s - s_hat, s_hat, (sub_add_cancel s s_hat).symm, ?_,
          by simp [s_hat], by simp [s_hat, hlam_nn]⟩
        simp only [PiLp.sub_apply, s_hat, vec2_zero, vec2_one]
        dsimp only [lam, val]
        field_simp [hden_ne]
        ring
    have heq_hs : S = {s | inner ℝ (vec2 ((b * m + 2 * a) * b) ((b * m + 2 * a) * (-2 * a))) s -
        ((b * m + 2 * a) * (b * d - 2 * a * e)) ≤ 0} := by
      ext s
      simp only [S, hsign s, Set.mem_ofPred_eq, inner_vec2, vec2_zero, vec2_one]
      have hid : (b * m + 2 * a) * b * s 0 + (b * m + 2 * a) * (-2 * a) * s 1 -
          ((b * m + 2 * a) * (b * d - 2 * a * e)) =
          -((-(b * m + 2 * a)) * (b * s 0 - 2 * a * s 1 - b * d + 2 * a * e)) := by ring
      rw [hid]
      constructor <;> intro h <;> linarith
    rw [heq_hs]
    have hα : vec2 ((b * m + 2 * a) * b) ((b * m + 2 * a) * (-2 * a)) ≠ 0 := fun h0 ↦ by
      have h1 : vec2 ((b * m + 2 * a) * b) ((b * m + 2 * a) * (-2 * a)) 1 = 0 := by rw [h0]; rfl
      simp only [vec2_one] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_right (fun h ↦ ha (by linarith))
      apply hpar; linarith
    exact IsClosedHalfspace.isConvexPolyhedron
      (isClosedHalfspace_iff.mpr
        ⟨vec2 ((b * m + 2 * a) * b) ((b * m + 2 * a) * (-2 * a)),
          (b * m + 2 * a) * (b * d - 2 * a * e), hα, rfl⟩)

/-- Clarifies line 436 of `\label{Prop-3}`: at a single point `0` on the boundary edge of the
lower halfplane $P = \{y \mid y_1 \le 0\}$ with $q_p(y) = (y_0 + y_1)^2$, `∂(q_p + δ_P)(0)` is a
strict subset of the Prop. 3 Minkowski sum (`vec2 1 1` lies in the Minkowski sum but not in
`∂(q_p + δ_P)(0)`). -/
theorem subdifferential_halfplane_zero_ne_prop3_formula :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 ≤ 0}
    let M : Set (EuclideanSpace ℝ (Fin 2)) :=
      {s | ∃ s_bar s_hat : EuclideanSpace ℝ (Fin 2), s = s_bar + s_hat ∧
        2 * s_bar 0 - 2 * s_bar 1 = 0 ∧ s_hat 0 = 0 ∧ 0 ≤ s_hat 1}
    vec2 1 1 ∈ M ∧
      vec2 1 1 ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (((z 0 + z 1) ^ 2 : ℝ) : EReal) + charIndicator P z) 0 := by
  intro P M
  refine ⟨⟨vec2 1 1, 0, (add_zero _).symm, by simp, by simp, le_rfl⟩, ?_⟩
  intro hmem
  have hP : Convex ℝ P := fun x hx y hy a b ha hb _ ↦ by
    simp only [P, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := by simp [P]
  have h0e : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 * (0 : EuclideanSpace ℝ (Fin 2)) 0 + 0 := by simp
  have h0ri : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Ioo (-δ) δ, (0 : EuclideanSpace ℝ (Fin 2)) + vec2 t (0 * t) ∈ P :=
    ⟨1, zero_lt_one, fun t _ ↦ by simp [P]⟩
  have hPint : ∃ y₀ ∈ P, y₀ 1 - 0 * y₀ 0 - 0 < 0 := ⟨vec2 0 (-1), by simp [P], by simp⟩
  have hsub := subdifferential_parabolic_linearBoundary_eq_ray
    (a := 1) (b := 2) (c := 1) 0 0 0 0 0 zero_lt_one zero_lt_one (by norm_num) hP
    (fun y hy ↦ by simp only [P, Set.mem_ofPred_eq] at hy ⊢; linarith)
    h0P h0e h0ri hPint
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (planarQuad 1 2 1 0 0 0 z : EReal) + charIndicator P z) =
      fun z ↦ (((z 0 + z 1) ^ 2 : ℝ) : EReal) + charIndicator P z := by
    ext z; congr 2; rw [planarQuad_apply]; ring
  rw [← hfun, hsub] at hmem
  rcases hmem with ⟨s_hat, h01, -, heq⟩
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  simp only [PiLp.add_apply, vec2_zero, PiLp.zero_apply] at h0
  simp only [zero_mul, neg_zero] at h01
  linarith

end LinearEdges

/-! ### 3. Corollary 2: Parallel Linear Edges (lines 457–479) -/

section Corollary2ParallelEdge

/-- For any positive slope $m > 0$ and intercept $q$, `bilinearEdgeConjParabolic m q` is a
parabolic function (`IsParabolicFun`). -/
theorem isParabolicFun_bilinearEdgeConjParabolic {m : ℝ} (q : ℝ) (hm : 0 < m) :
    IsParabolicFun (bilinearEdgeConjParabolic m q) := by
  rw [isParabolicFun_iff]
  refine ⟨1 / (4 * m), 1 / 2, m / 4, -q / (2 * m), q / 2, q ^ 2 / (4 * m),
    by positivity, by positivity, ?_, ?_⟩
  · field_simp [hm.ne']; ring
  · ext s; rw [planarQuad_apply, bilinearEdgeConjParabolic_apply]; ring

/-- **Erratum verification for `\label{Cor-2}` (line 470)**: substituting `a = 1/(4m)`, `b = 1/2`,
`d = -q/(2m)`, `e = q/2` into Proposition 3's gradient line equation gives `m s̄₀ - s̄₁ + q = 0`
(not `m s̄₀ - s̄₁ + q / (2m) = 0`, which differs whenever `q ≠ 0`, `m ≠ 1/2`, `m ≠ -1/2`). -/
theorem cor2_gradient_line_equation {m : ℝ} (q : ℝ) (hm : m ≠ 0)
    (s_bar : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * s_bar 0 - 2 * (1 / (4 * m)) * s_bar 1 - (1 / 2) * (-q / (2 * m)) +
      2 * (1 / (4 * m)) * (q / 2) = 0 ↔
      m * s_bar 0 - s_bar 1 + q = 0 := by
  have h : (1 / 2 : ℝ) * s_bar 0 - 2 * (1 / (4 * m)) * s_bar 1 - (1 / 2) * (-q / (2 * m)) +
      2 * (1 / (4 * m)) * (q / 2) = (m * s_bar 0 - s_bar 1 + q) / (2 * m) := by
    field_simp [hm]; ring
  rw [h, div_eq_zero_iff]
  exact ⟨fun hx ↦ hx.resolve_right (mul_ne_zero two_ne_zero hm), Or.inl⟩

/-- **Corollary 2 (`\label{Cor-2}`, line 457)**: on any region $P$ (convex or nonconvex Type 3)
containing a relative-interior segment around $x$ along the parallel edge
$y_1 = (-1/m) y_0 + c_0$ and approached from $\{y \in P \mid 0 < y_1 + (1/m) y_0 - c_0\}$, the
subdifferential $\partial(\mathrm{bilinearEdgeConjParabolic}\ m\ q + \delta_P)(x)$ is contained in a
single ray along $\{s \mid m s_0 - s_1 + q = 0\}$. -/
theorem cor2_parallel_edge_subdifferential_eq_single_ray {m : ℝ} (q c₀ : ℝ) (hm : 0 < m)
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hxP : x ∈ P) (hx_edge : x 1 = (-1 / m) * x 0 + c₀)
    (hx_ri : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, x + vec2 t ((-1 / m) * t) ∈ P)
    (hP_near : ∃ seq : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ k, seq k ∈ P) ∧ (∀ k, 0 < seq k 1 + (1 / m) * seq k 0 - c₀) ∧
      Filter.Tendsto seq Filter.atTop (𝓝 x)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (bilinearEdgeConjParabolic m q z : EReal) + charIndicator P z) x ⊆
      {s : EuclideanSpace ℝ (Fin 2) |
        m * s 0 - s 1 + q = 0 ∧ s 1 ≤ (m * c₀ - q) / 2 + q} := by
  intro s hs
  rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem hxP, add_zero] at hs
  rcases hs with ⟨-, -, hle⟩
  have hconst : ∀ y : EuclideanSpace ℝ (Fin 2),
      y 1 = (-1 / m) * y 0 + c₀ →
      bilinearEdgeConjParabolic m q y =
        (m * c₀ - q) ^ 2 / (4 * m) + q * ((-1 / m) * y 0 + c₀) := fun y hy ↦ by
    rw [bilinearEdgeConjParabolic_apply, hy]
    field_simp [hm.ne']; ring
  obtain ⟨δ, hδ_pos, hseg⟩ := hx_ri
  have hpt1 : x + vec2 (δ / 2) ((-1 / m) * (δ / 2)) ∈ P :=
    hseg (δ / 2) ⟨by linarith, by linarith⟩
  have hpt2 : x + vec2 (-(δ / 2)) ((-1 / m) * (-(δ / 2))) ∈ P :=
    hseg (-(δ / 2)) ⟨by linarith, by linarith⟩
  have hle1 := hle (x + vec2 (δ / 2) ((-1 / m) * (δ / 2)))
  have hle2 := hle (x + vec2 (-(δ / 2)) ((-1 / m) * (-(δ / 2))))
  rw [charIndicator_of_mem hpt1, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
    innerₗ_apply_apply, add_sub_cancel_left, inner_vec2, vec2_zero, vec2_one] at hle1
  rw [charIndicator_of_mem hpt2, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
    innerₗ_apply_apply, add_sub_cancel_left, inner_vec2, vec2_zero, vec2_one] at hle2
  have hp1 : (x + vec2 (δ / 2) ((-1 / m) * (δ / 2))) 1 =
      (-1 / m) * (x + vec2 (δ / 2) ((-1 / m) * (δ / 2))) 0 + c₀ := by
    simp only [PiLp.add_apply, vec2_zero, vec2_one]; rw [hx_edge]; ring
  have hp2 : (x + vec2 (-(δ / 2)) ((-1 / m) * (-(δ / 2)))) 1 =
      (-1 / m) * (x + vec2 (-(δ / 2)) ((-1 / m) * (-(δ / 2)))) 0 + c₀ := by
    simp only [PiLp.add_apply, vec2_zero, vec2_one]; rw [hx_edge]; ring
  rw [hconst _ hp1, hconst _ hx_edge] at hle1
  rw [hconst _ hp2, hconst _ hx_edge] at hle2
  simp only [PiLp.add_apply, vec2_zero] at hle1 hle2
  have hs_perp : m * s 0 - s 1 + q = 0 := by
    have hid1 : (δ / 2) * (s 0 - (1 / m) * s 1 + q / m) =
        ((m * c₀ - q) ^ 2 / (4 * m) + q * (-1 / m * x 0 + c₀) +
          (δ / 2 * s 0 + -1 / m * (δ / 2) * s 1)) -
        ((m * c₀ - q) ^ 2 / (4 * m) + q * (-1 / m * (x 0 + δ / 2) + c₀)) := by
      field_simp [hm.ne']; ring
    have hid2 : -(δ / 2) * (s 0 - (1 / m) * s 1 + q / m) =
        ((m * c₀ - q) ^ 2 / (4 * m) + q * (-1 / m * x 0 + c₀) +
          (-(δ / 2) * s 0 + -1 / m * -(δ / 2) * s 1)) -
        ((m * c₀ - q) ^ 2 / (4 * m) + q * (-1 / m * (x 0 + -(δ / 2)) + c₀)) := by
      field_simp [hm.ne']; ring
    have hdiff1 : (δ / 2) * (s 0 - (1 / m) * s 1 + q / m) ≤ 0 := hid1 ▸ sub_nonpos.mpr hle1
    have hdiff2 : -(δ / 2) * (s 0 - (1 / m) * s 1 + q / m) ≤ 0 := hid2 ▸ sub_nonpos.mpr hle2
    have heq0 : (δ / 2) * (s 0 - (1 / m) * s 1 + q / m) = 0 := by linarith
    have heq_s := (mul_eq_zero.mp heq0).resolve_left (half_pos hδ_pos).ne'
    have hmul := congrArg (m * ·) heq_s
    field_simp [hm.ne'] at hmul
    linarith
  have hs0_eq : s 0 = (s 1 - q) / m := by field_simp [hm.ne']; linarith
  refine ⟨hs_perp, ?_⟩
  obtain ⟨seq, hseqP, hseq_pos, hseq_lim⟩ := hP_near
  let eps : ℕ → ℝ := fun k ↦ seq k 1 + (1 / m) * seq k 0 - c₀
  have hbound : ∀ k : ℕ, s 1 - q ≤ (m / 4) * eps k + (m * c₀ - q) / 2 := fun k ↦ by
    have hk := hle (seq k)
    rw [charIndicator_of_mem (hseqP k), add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff,
      innerₗ_apply_apply, inner_vec2, PiLp.sub_apply, PiLp.sub_apply] at hk
    have hval1 : bilinearEdgeConjParabolic m q (seq k) =
        (seq k 0 + m * seq k 1 - q) ^ 2 / (4 * m) + q * seq k 1 := by
      rw [bilinearEdgeConjParabolic_apply]; field_simp [hm.ne']; ring
    have hval2 : bilinearEdgeConjParabolic m q x =
        (m * c₀ - q) ^ 2 / (4 * m) + q * x 1 := by
      rw [hconst _ hx_edge, hx_edge]
    rw [hval1, hval2, hs0_eq, hx_edge] at hk
    have hid_lhs : ((seq k 0 - x 0) * ((s 1 - q) / m) +
        (seq k 1 - ((-1 / m) * x 0 + c₀)) * s 1) -
        (q * seq k 1 - q * ((-1 / m) * x 0 + c₀)) = (s 1 - q) * eps k := by
      dsimp only [eps]; field_simp [hm.ne']; ring
    have hid_seq : seq k 0 + m * seq k 1 - q = m * eps k + (m * c₀ - q) := by
      dsimp only [eps]; field_simp [hm.ne']; ring
    have hid_rhs : (seq k 0 + m * seq k 1 - q) ^ 2 / (4 * m) - (m * c₀ - q) ^ 2 / (4 * m) =
        eps k * ((m / 4) * eps k + (m * c₀ - q) / 2) := by
      rw [hid_seq]; field_simp [hm.ne']; ring
    have hmul_le : (s 1 - q) * eps k ≤ eps k * ((m / 4) * eps k + (m * c₀ - q) / 2) := by
      rw [← hid_lhs, ← hid_rhs]
      linarith
    exact le_of_mul_le_mul_right (hmul_le.trans_eq (mul_comm _ _)) (hseq_pos k)
  have heps_lim : Filter.Tendsto eps Filter.atTop (𝓝 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + (1 / m) * y 0 - c₀) :=
      (continuous_eval_one.add (continuous_const.mul continuous_eval_zero)).sub continuous_const
    have hx_val : x 1 + (1 / m) * x 0 - c₀ = 0 := by rw [hx_edge]; ring
    have hcomp : Filter.Tendsto (fun k ↦ (seq k 1 + (1 / m) * seq k 0 - c₀))
        Filter.atTop (𝓝 (x 1 + (1 / m) * x 0 - c₀)) := (hcont.tendsto x).comp hseq_lim
    rw [hx_val] at hcomp
    exact hcomp
  have hrhs_lim : Filter.Tendsto (fun k ↦ (m / 4) * eps k + (m * c₀ - q) / 2)
      Filter.atTop (𝓝 ((m * c₀ - q) / 2)) := by
    simpa using (tendsto_const_nhds.mul heps_lim).add tendsto_const_nhds
  have hle_lim : s 1 - q ≤ (m * c₀ - q) / 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Filter.Eventually.of_forall hbound)
  linarith

/-- Piece 5 nonconvex Type 3 region from Example 1 (`\label{ex1}`, line 677; referenced in
line 475): $\{s \in \mathbb{R}^2 \mid -s_0 - s_1 \le 0 \land s_0 + s_1 - 2 \le 0 \land
  8 s_0 - (s_0 + s_1)^2 \le 0\}$. -/
def piece5ExampleRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ 8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0}

theorem piece5ExampleRegion_def : piece5ExampleRegion =
    {s : EuclideanSpace ℝ (Fin 2) | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧
      8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0} := (rfl)

@[simp, grind =]
theorem mem_piece5ExampleRegion_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ piece5ExampleRegion ↔ -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧
      8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0 := Iff.rfl

/-- `piece5ExampleRegion` is a parabolic region (`IsParabolicRegion`). -/
theorem isParabolicRegion_piece5ExampleRegion : IsParabolicRegion piece5ExampleRegion := by
  rw [isParabolicRegion_iff]
  let a : Fin 3 → ℝ := ![0, 0, -1]
  let b : Fin 3 → ℝ := ![0, 0, -2]
  let c : Fin 3 → ℝ := ![0, 0, -1]
  let d : Fin 3 → ℝ := ![-1, 1, 8]
  let e : Fin 3 → ℝ := ![-1, 1, 0]
  let f₀ : Fin 3 → ℝ := ![0, -2, 0]
  refine ⟨3, a, b, c, d, e, f₀, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [d]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [d]))))
    · exact Or.inl (by norm_num [a])
  · fin_cases i <;> simp [a, b, c]; norm_num
  · ext s
    simp only [mem_piece5ExampleRegion_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true, planarQuad_apply, a, b, c, d, e, f₀,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩

/-- Concrete Section 3 Type 3 conjugate piece witness: Example 1 Piece 5
(`s ↦ (s 0 + s 1)^2 / 4` on `piece5ExampleRegion`, lines 247 & 677). -/
theorem isConjugatePieceType3_piece5Example :
    IsConjugatePieceType3 (fun s : EuclideanSpace ℝ (Fin 2) ↦ (s 0 + s 1) ^ 2 / 4)
      piece5ExampleRegion := by
  rw [isConjugatePieceType3_iff]
  refine ⟨isParabolicFun_iff.mpr ⟨1 / 4, 1 / 2, 1 / 4, 0, 0, 0, by norm_num, by norm_num,
      by norm_num, ?_⟩,
    isParabolicRegion_piece5ExampleRegion, vec2 1 1, 0, 2, -1, -2, -1, 8, 0, 0, ?_, by norm_num,
    Or.inl (by norm_num), by norm_num, ?_, ?_⟩
  · ext s; simp only [planarQuad_apply]; ring
  · intro h0
    have h00 : vec2 1 1 0 = 0 := by rw [h0]; rfl
    simp at h00
  · intro x hx y hy u v hu hv huv
    have hconv := convexOn_univ_planarQuad_of_disc_eq_zero (by norm_num) (by norm_num)
      (by norm_num : (2 : ℝ) ^ 2 - 4 * 1 * 1 = 0) (-8) 0 0
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
    simp only [smul_eq_mul] at hle
    have h1 : planarQuad (-(-1)) (-(-2)) (-(-1)) (-8) (-0) (-0) =
        planarQuad 1 2 1 (-8) 0 0 := by
      ext z; simp only [planarQuad_apply]; ring
    rw [h1]
    change planarQuad (-(-1)) (-(-2)) (-(-1)) (-8) (-0) (-0) x ≤ 0 at hx
    change planarQuad (-(-1)) (-(-2)) (-(-1)) (-8) (-0) (-0) y ≤ 0 at hy
    rw [h1] at hx hy
    exact hle.trans (by nlinarith)
  · ext s
    simp only [mem_piece5ExampleRegion_iff, Set.mem_ofPred_eq, inner_vec2, vec2_zero, vec2_one,
      planarQuad_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact ray subdifferential along the edge $x_0 + x_1 = 0$ ($t > 0$) of Piece 5 of Example 1
(lines 475–478): $\partial((x_0 + x_1)^2 / 4 + \delta_{P_5})(-t, t) =
\{s \mid s_1 - s_0 = 0 \land s_1 \le 0\}$. -/
theorem subdifferential_piece5ExampleRegion_ray {t : ℝ} (ht : 0 < t) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (((x 0 + x 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator piece5ExampleRegion x)
      (vec2 (-t) t) =
      {s : EuclideanSpace ℝ (Fin 2) | s 1 - s 0 = 0 ∧ s 1 ≤ 0} := by
  have hx_mem : vec2 (-t) t ∈ piece5ExampleRegion := by
    rw [mem_piece5ExampleRegion_iff, vec2_zero, vec2_one]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  ext s
  rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem hx_mem, add_zero]
  simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one, neg_add_cancel,
    zero_pow (by decide : 2 ≠ 0), zero_div, EReal.coe_zero, zero_add]
  constructor
  · rintro ⟨-, -, hle⟩
    have hpt1 : vec2 (-(t + 1)) (t + 1) ∈ piece5ExampleRegion := by
      rw [mem_piece5ExampleRegion_iff, vec2_zero, vec2_one]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    have hpt2 : vec2 (-(t / 2)) (t / 2) ∈ piece5ExampleRegion := by
      rw [mem_piece5ExampleRegion_iff, vec2_zero, vec2_one]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    have h1 := hle (vec2 (-(t + 1)) (t + 1))
    have h2 := hle (vec2 (-(t / 2)) (t / 2))
    rw [charIndicator_of_mem hpt1, add_zero, innerₗ_apply_apply, inner_vec2, PiLp.sub_apply,
      PiLp.sub_apply, EReal.coe_le_coe_iff] at h1
    rw [charIndicator_of_mem hpt2, add_zero, innerₗ_apply_apply, inner_vec2, PiLp.sub_apply,
      PiLp.sub_apply, EReal.coe_le_coe_iff] at h2
    simp only [vec2_zero, vec2_one] at h1 h2
    have hdiff1 : -s 0 + s 1 ≤ 0 := by linarith
    have hdiff2 : (t / 2) * (s 0 - s 1) ≤ 0 := by linarith
    have hdiff2' : s 0 - s 1 ≤ 0 := nonpos_of_mul_nonpos_right hdiff2 (half_pos ht)
    have hseq : s 1 - s 0 = 0 := by linarith
    have hs1 : s 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let ε : ℝ := min 2 (2 * s 1)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε_le2 : ε ≤ 2 := min_le_left _ _
      have hε_lt : ε < 4 * s 1 := (min_le_right _ _).trans_lt (by linarith)
      have hpt3 : vec2 0 ε ∈ piece5ExampleRegion := by
        rw [mem_piece5ExampleRegion_iff, vec2_zero, vec2_one]
        exact ⟨by linarith, by linarith, by nlinarith⟩
      have h3 := hle (vec2 0 ε)
      rw [charIndicator_of_mem hpt3, add_zero, innerₗ_apply_apply, inner_vec2, PiLp.sub_apply,
        PiLp.sub_apply, EReal.coe_le_coe_iff] at h3
      simp only [vec2_zero, vec2_one] at h3
      have hs0_eq : s 0 = s 1 := by linarith
      rw [hs0_eq] at h3
      have hstep : ε * s 1 ≤ ε ^ 2 / 4 := by linarith
      have hdiv : s 1 ≤ ε / 4 := by
        have hid : ε * s 1 ≤ ε * (ε / 4) := by linarith
        exact le_of_mul_le_mul_left hid hε_pos
      linarith
    exact ⟨hseq, hs1⟩
  · rintro ⟨hseq, hs1⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    by_cases hy : y ∈ piece5ExampleRegion
    · rw [charIndicator_of_mem hy, add_zero, innerₗ_apply_apply, inner_vec2, PiLp.sub_apply,
        PiLp.sub_apply, vec2_zero, vec2_one, EReal.coe_le_coe_iff]
      rw [mem_piece5ExampleRegion_iff] at hy
      have hs0_eq : s 0 = s 1 := by linarith
      rw [hs0_eq]
      have hid : (y 0 - -t) * s 1 + (y 1 - t) * s 1 = s 1 * (y 0 + y 1) := by ring
      rw [hid]
      have hle0 : s 1 * (y 0 + y 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs1 (by linarith [hy.1])
      have hsq : 0 ≤ (y 0 + y 1) ^ 2 / 4 := by positivity
      linarith
    · rw [charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- **Erratum check for line 477**: along $x_0 + x_1 = 0$, the gradient of $(x_0 + x_1)^2 / 4$
vanishes (`vec2 0 0`), rather than equaling `(1/2)(s₁ - s₂)`. -/
theorem grad_piece5_at_ray_eq_zero (t : ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1) ^ 2 / 4) 0 (vec2 (-t) t) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1) ^ 2 / 4) =
      planarQuad (1 / 4) (1 / 2) (1 / 4) 0 0 0 := by
    ext x; rw [planarQuad_apply]; ring
  rw [hfun]
  have hg := hasGradientAt_planarQuad (1 / 4) (1 / 2) (1 / 4) 0 0 0 (vec2 (-t) t)
  have hvec : vec2 (2 * (1 / 4) * (vec2 (-t) t) 0 + (1 / 2) * (vec2 (-t) t) 1 + 0)
      ((1 / 2) * (vec2 (-t) t) 0 + 2 * (1 / 4) * (vec2 (-t) t) 1 + 0) = 0 :=
    ext_vec2 (by simp; ring) (by simp; ring)
  rw [hvec] at hg
  exact hg

end Corollary2ParallelEdge

end Papers.arxiv_2609_19343

end
