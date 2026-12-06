module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, "On the Strong
   Quasiconvexity of Norms and Distance Functions", arXiv:2605.25614v2,
   https://arxiv.org/abs/2605.25614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2605_25614.Basic

/-!
# Vial's Strongly Convex Sets, Euclidean Projections, and Sphere Strong Quasiconvexity Estimates

This module formalizes the second half of Section 3 (Strongly Convex Sets and Euclidean Distance
Estimates) of V. S. T. Long and N. M. Nam, *On the Strong Quasiconvexity of Norms and Distance
Functions* (`arXiv:2605.25614v2`), under standard Lean axioms.

It develops the geometry of Vial's strongly convex sets in `EuclideanSpace ℝ (Fin n)`, the
single-valued Euclidean metric projection onto nonempty closed convex sets, the sphere-level
quadratic strong quasiconvexity inequality for the Euclidean distance function to a compact
strongly convex set under projection metric regularity on the sphere, its radial specialization to
closed Euclidean balls, and the counterexample showing that uniform projection lower bounds cannot
hold on arbitrary exterior neighborhoods of a closed ball:
1. **Euclidean spindle sets and Vial's strongly convex sets**: the intersection `spindleSet R x y`
   (`D_R(x, y)`) of all closed Euclidean balls of radius `R` containing `x` and `y`, segment
   inclusion, midpoint ball containment when `‖x - y‖ ≤ 2 * R`, degeneracy to `Set.univ` when
   `2 * R < ‖x - y‖`, Vial's strong convexity predicate `IsVialStronglyConvex R Ω`, convexity,
   automatic diameter bound `‖x - y‖ ≤ 2 * R`, closed-ball instances, and stability under
   nonempty intersection.
2. **Vial's ball-inclusion property**: complete Euclidean proof that the closed ball centered at
   `(1 - lam) • p₁ + lam • p₂` of radius `lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)` lies inside
   `spindleSet R p₁ p₂` (and hence inside any `R`-strongly convex set containing `p₁` and `p₂`),
   together with strict convexity (`Convex.IsStrictlyConvexSet`) of every Vial strongly convex set.
3. **Single-valued Euclidean projection**: `euclideanProj Ω x` built on `Convex.generalizedProj`,
   membership, agreement of residual norm with `Metric.infDist`, variational-inequality and
   minimum-distance characterizations, nonexpansiveness (`1`-Lipschitz continuity), and explicit
   radial formulas outside closed Euclidean balls.
4. **Sphere strong quasiconvexity estimate for strongly convex sets**: quantitative proof of the
   quadratic `Metric.infDist` inequality along chords of `Metric.sphere 0 r` disjoint from a
   compact `R`-strongly convex set `Ω` with explicit modulus `σ = c ^ 2 / R` (`0 < c ≤ c₀`), plus
   the existential `∃ σ > 0` formulation.
5. **Euclidean ball specialization and intended-domain witnesses**: radial projection identity and
   exact scaling factor `R / r` on `Metric.sphere 0 r` for `Metric.closedBall 0 R` (`0 < R < r`),
   direct instantiation of the sphere distance estimate on `Metric.closedBall 0 R`, and positive-
   dimensional antipodal witnesses.
6. **Failure of uniform projection lower bounds on exterior neighborhoods**: construction in every
   neighborhood `U ∈ nhds x₀` of a point `x₀ ∉ Metric.closedBall 0 R` (`R > 0`, and in particular
   the closed unit ball `R = 1`) of two distinct exterior points `x₁, x₂ ∈ U` sharing the same
   Euclidean projection, refuting any positive Lipschitz lower bound for `euclideanProj` on `U`.

## Main declarations

* `Papers.arxiv_2605_25614.spindleSet`, `Papers.arxiv_2605_25614.mem_spindleSet_iff`,
  `Papers.arxiv_2605_25614.segment_subset_spindleSet`,
  `Papers.arxiv_2605_25614.IsVialStronglyConvex`,
  `Papers.arxiv_2605_25614.IsVialStronglyConvex.convex`,
  `Papers.arxiv_2605_25614.IsVialStronglyConvex.norm_sub_le_two_mul`,
  `Papers.arxiv_2605_25614.isVialStronglyConvex_closedBall`: Euclidean spindle sets and Vial's
  strongly convex sets.
* `Papers.arxiv_2605_25614.closedBall_combo_subset_spindleSet`,
  `Papers.arxiv_2605_25614.IsVialStronglyConvex.closedBall_combo_subset`,
  `Papers.arxiv_2605_25614.IsVialStronglyConvex.isStrictlyConvexSet`: Vial's quadratic ball
  inclusion inside spindles and strongly convex sets.
* `Papers.arxiv_2605_25614.euclideanProj`, `Papers.arxiv_2605_25614.euclideanProj_mem`,
  `Papers.arxiv_2605_25614.norm_sub_euclideanProj_eq_infDist`,
  `Papers.arxiv_2605_25614.eq_euclideanProj_iff_inner_le_zero`,
  `Papers.arxiv_2605_25614.eq_euclideanProj_iff_norm_eq_infDist`,
  `Papers.arxiv_2605_25614.norm_euclideanProj_sub_le`,
  `Papers.arxiv_2605_25614.euclideanProj_closedBall_zero_of_le`: single-valued Euclidean metric
  projection and radial closed-ball projection formula.
* `Papers.arxiv_2605_25614.infDist_combo_le_on_sphere_of_isVialStronglyConvex`,
  `Papers.arxiv_2605_25614.exists_sigma_infDist_combo_le_on_sphere_of_isVialStronglyConvex`:
  quadratic strong quasiconvexity inequality along sphere chords for compact Vial strongly convex
  sets.
* `Papers.arxiv_2605_25614.euclideanProj_closedBall_zero_on_sphere`,
  `Papers.arxiv_2605_25614.norm_euclideanProj_sub_closedBall_zero_on_sphere`,
  `Papers.arxiv_2605_25614.infDist_combo_le_on_sphere_closedBall_zero`: radial sphere-projection
  scaling and sphere distance inequality for `Metric.closedBall 0 R`.
* `Papers.arxiv_2605_25614.exists_pair_in_nhds_outside_unitBall_projection_eq`,
  `Papers.arxiv_2605_25614.not_exists_pos_projection_lower_bound_on_nhds`: radial collapse of
  Euclidean projections on every exterior neighborhood of the closed unit ball.

## Source correspondence

Read against `LN-Strong_quasiconvexity-260828_to_Arxiv.tex` (Section 3, lines 862–1095):
* Lines 865–881 (`D_R(x, y)` and Definition 3.8): `spindleSet`,
  `spindleSet_def`, `mem_spindleSet_iff`, `segment_subset_spindleSet`,
  `spindleSet_subset_closedBall_midpoint`, `spindleSet_eq_univ_of_two_mul_lt`,
  `IsVialStronglyConvex`, `isVialStronglyConvex_def`, `isVialStronglyConvex_iff`,
  `IsVialStronglyConvex.convex`, `IsVialStronglyConvex.norm_sub_le_two_mul`,
  `isVialStronglyConvex_closedBall`, `IsVialStronglyConvex.inter`.
* Lines 896–897, 932–950 (Euclidean projection `P_Ω` and Vial's ball-inclusion characterization):
  `closedBall_combo_subset_spindleSet`, `IsVialStronglyConvex.closedBall_combo_subset`,
  `IsVialStronglyConvex.isStrictlyConvexSet`, `euclideanProj`, `euclideanProj_def`,
  `euclideanProj_mem`, `norm_sub_euclideanProj_eq_infDist`,
  `eq_euclideanProj_iff_inner_le_zero`, `eq_euclideanProj_iff_norm_eq_infDist`,
  `norm_euclideanProj_sub_le`, `euclideanProj_closedBall_zero_of_le`.
* Theorem 3.9 (lines 886–1017):
  `infDist_combo_le_on_sphere_of_isVialStronglyConvex`,
  `exists_sigma_infDist_combo_le_on_sphere_of_isVialStronglyConvex`.
* Remark 3.10 (lines 1020–1041):
  `euclideanProj_closedBall_zero_on_sphere`,
  `norm_euclideanProj_sub_closedBall_zero_on_sphere`,
  `infDist_combo_le_on_sphere_closedBall_zero`,
  `exists_distinct_sphere_pair_closedBall_zero`.
* Example 3.11 (lines 1047–1094):
  `exists_pair_in_nhds_outside_closedBall_projection_eq`,
  `exists_pair_in_nhds_outside_unitBall_projection_eq`,
  `not_exists_pos_projection_lower_bound_on_nhds_closedBall`,
  `not_exists_pos_projection_lower_bound_on_nhds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2605_25614

/-! ### 1. Euclidean Spindle Sets and Vial's Strongly Convex Sets -/

section SpindleAndStronglyConvex

/-- The Euclidean `R`-spindle `D_R(x, y)` in `EuclideanSpace ℝ (Fin n)`, defined as the
intersection of all closed Euclidean balls of radius `R` containing both `x` and `y`. -/
@[expose, nolint defsWithUnderscore]
def spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂₀ {B : Set (EuclideanSpace ℝ (Fin n)) |
    (∃ c : EuclideanSpace ℝ (Fin n), B = Metric.closedBall c R) ∧ x ∈ B ∧ y ∈ B}

/-- Definitional unfolding of `spindleSet`. -/
theorem spindleSet_def {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    spindleSet R x y =
      ⋂₀ {B : Set (EuclideanSpace ℝ (Fin n)) |
        (∃ c : EuclideanSpace ℝ (Fin n), B = Metric.closedBall c R) ∧ x ∈ B ∧ y ∈ B} := rfl

/-- Pointwise membership characterization of `spindleSet R x y`: `z` lies in `spindleSet R x y` if
and only if every closed Euclidean ball of radius `R` containing `x` and `y` also contains `z`. -/
@[simp, grind =]
theorem mem_spindleSet_iff {n : ℕ} {R : ℝ} {x y z : EuclideanSpace ℝ (Fin n)} :
    z ∈ spindleSet R x y ↔
      ∀ c : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.closedBall c R → y ∈ Metric.closedBall c R → z ∈ Metric.closedBall c R := by
  rw [spindleSet_def, Set.mem_sInter]
  constructor
  · intro hz c hx hy
    exact hz (Metric.closedBall c R) ⟨⟨c, rfl⟩, hx, hy⟩
  · rintro hz B ⟨⟨c, rfl⟩, hx, hy⟩
    exact hz c hx hy

/-- Symmetry of `spindleSet R x y` in its endpoints `x` and `y`. -/
theorem spindleSet_comm {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    spindleSet R x y = spindleSet R y x := by
  ext z
  simp only [mem_spindleSet_iff]
  exact ⟨fun hz c hy hx ↦ hz c hx hy, fun hz c hx hy ↦ hz c hy hx⟩

/-- The left endpoint `x` always belongs to `spindleSet R x y`. -/
theorem left_mem_spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    x ∈ spindleSet R x y :=
  mem_spindleSet_iff.mpr fun _ hx _ ↦ hx

/-- The right endpoint `y` always belongs to `spindleSet R x y`. -/
theorem right_mem_spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ spindleSet R x y :=
  mem_spindleSet_iff.mpr fun _ _ hy ↦ hy

/-- Every Euclidean spindle `spindleSet R x y` contains the closed line segment `segment ℝ x y`. -/
theorem segment_subset_spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    segment ℝ x y ⊆ spindleSet R x y := fun _ hz ↦
  mem_spindleSet_iff.mpr fun c hx hy ↦ (convex_closedBall c R).segment_subset hx hy hz

/-- Every Euclidean spindle `spindleSet R x y` is convex. -/
theorem convex_spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (spindleSet R x y) := by
  rw [spindleSet_def]
  refine convex_sInter ?_
  rintro B ⟨⟨c, rfl⟩, _, _⟩
  exact convex_closedBall c R

/-- Every Euclidean spindle `spindleSet R x y` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_spindleSet {n : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    IsClosed (spindleSet R x y) := by
  rw [spindleSet_def]
  refine isClosed_sInter ?_
  rintro B ⟨⟨c, rfl⟩, _, _⟩
  exact Metric.isClosed_closedBall

/-- When `‖x - y‖ ≤ 2 * R`, the midpoint `(2⁻¹ : ℝ) • (x + y)` is the center of a closed ball of
radius `R` containing both `x` and `y`, so `spindleSet R x y` is contained in that closed ball. -/
theorem spindleSet_subset_closedBall_midpoint {n : ℕ} {R : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x - y‖ ≤ 2 * R) :
    spindleSet R x y ⊆ Metric.closedBall ((2⁻¹ : ℝ) • (x + y)) R := by
  intro z hz
  let m : EuclideanSpace ℝ (Fin n) := (2⁻¹ : ℝ) • (x + y)
  have hxm : x ∈ Metric.closedBall m R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : x - m = (2⁻¹ : ℝ) • (x - y) := by
      dsimp only [m]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hym : y ∈ Metric.closedBall m R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - m = (-(2⁻¹ : ℝ)) • (x - y) := by
      dsimp only [m]
      module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  exact mem_spindleSet_iff.mp hz m hxm hym

/-- When `2 * R < ‖x - y‖`, no closed ball of radius `R` contains both `x` and `y`, so the defining
intersection `spindleSet R x y` over the empty family equals `Set.univ`. -/
theorem spindleSet_eq_univ_of_two_mul_lt {n : ℕ} {R : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : 2 * R < ‖x - y‖) :
    spindleSet R x y = Set.univ := by
  ext z
  simp only [mem_spindleSet_iff, Set.mem_univ, iff_true]
  intro c hxc hyc
  rw [Metric.mem_closedBall, dist_eq_norm] at hxc hyc
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
    calc
      ‖x - y‖ = ‖(x - c) + (c - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - c‖ + ‖c - y‖ := norm_add_le (x - c) (c - y)
      _ = ‖x - c‖ + ‖y - c‖ := by rw [norm_sub_rev c y]
  linarith

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin n)` is strongly convex with respect to `R` (in Vial's
sense) if `0 < R`, `Ω` is nonempty and bounded, and `spindleSet R x y ⊆ Ω` for all `x, y ∈ Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsVialStronglyConvex {n : ℕ} (R : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < R ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
    ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → spindleSet R x y ⊆ Ω

/-- Definitional unfolding of `IsVialStronglyConvex`. -/
theorem isVialStronglyConvex_def {n : ℕ} (R : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsVialStronglyConvex R Ω =
      (0 < R ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
        ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → spindleSet R x y ⊆ Ω) := rfl

/-- Logical equivalence unfolding `IsVialStronglyConvex R Ω`. -/
@[simp, grind =]
theorem isVialStronglyConvex_iff {n : ℕ} {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsVialStronglyConvex R Ω ↔
      0 < R ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
        ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → spindleSet R x y ⊆ Ω := Iff.rfl

/-- Positivity of the radius parameter `R` for a Vial strongly convex set. -/
theorem IsVialStronglyConvex.pos {n : ℕ} {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsVialStronglyConvex R Ω) : 0 < R :=
  hΩ.1

/-- Nonemptiness of a Vial strongly convex set. -/
theorem IsVialStronglyConvex.nonempty {n : ℕ} {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsVialStronglyConvex R Ω) : Ω.Nonempty :=
  hΩ.2.1

/-- Boundedness of a Vial strongly convex set. -/
theorem IsVialStronglyConvex.isBounded {n : ℕ} {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsVialStronglyConvex R Ω) : Bornology.IsBounded Ω :=
  hΩ.2.2.1

/-- Spindle containment `spindleSet R x y ⊆ Ω` for points `x, y` of a Vial strongly convex set. -/
theorem IsVialStronglyConvex.spindleSet_subset {n : ℕ} {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsVialStronglyConvex R Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    spindleSet R x y ⊆ Ω :=
  hΩ.2.2.2 hx hy

/-- Every Vial strongly convex set is convex. -/
theorem IsVialStronglyConvex.convex {n : ℕ} {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsVialStronglyConvex R Ω) : Convex ℝ Ω :=
  convex_iff_segment_subset.mpr fun x hx y hy ↦
    (segment_subset_spindleSet R x y).trans (hΩ.spindleSet_subset hx hy)

/-- Every Vial `R`-strongly convex set in `EuclideanSpace ℝ (Fin n)` has diameter at most `2 * R`:
if two points `x, y ∈ Ω` satisfied `2 * R < ‖x - y‖`, then `spindleSet R x y = Set.univ ⊆ Ω` would
contradict boundedness of `Ω` along the nonzero direction `x - y`. -/
theorem IsVialStronglyConvex.norm_sub_le_two_mul {n : ℕ} {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsVialStronglyConvex R Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ‖x - y‖ ≤ 2 * R := by
  by_contra hgt
  have hlt : 2 * R < ‖x - y‖ := lt_of_not_ge hgt
  have hv_pos : 0 < ‖x - y‖ := by linarith [hΩ.pos]
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := by
    rw [← spindleSet_eq_univ_of_two_mul_lt hlt]
    exact hΩ.spindleSet_subset hx hy
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ.isBounded
  let z : EuclideanSpace ℝ (Fin n) := ((max M 0 + 1) / ‖x - y‖) • (x - y)
  have hz_le : ‖z‖ ≤ M := hM z (huniv (Set.mem_univ z))
  have hz_norm : ‖z‖ = max M 0 + 1 := by
    have hcoeff : 0 ≤ (max M 0 + 1) / ‖x - y‖ := div_nonneg (by positivity) hv_pos.le
    rw [norm_smul, Real.norm_of_nonneg hcoeff, div_mul_cancel₀ _ hv_pos.ne']
  linarith [le_max_left M 0]

/-- Every closed Euclidean ball `Metric.closedBall c R` of positive radius `0 < R` is Vial strongly
convex with respect to `R`. -/
theorem isVialStronglyConvex_closedBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    IsVialStronglyConvex R (Metric.closedBall c R) := by
  refine ⟨hR, Metric.nonempty_closedBall.mpr hR.le, Metric.isBounded_closedBall,
    fun x hx y hy z hz ↦ ?_⟩
  exact mem_spindleSet_iff.mp hz c hx hy

/-- The intersection of two Vial `R`-strongly convex sets with nonempty overlap is again Vial
`R`-strongly convex. -/
theorem IsVialStronglyConvex.inter {n : ℕ} {R : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsVialStronglyConvex R Ω₁) (hΩ₂ : IsVialStronglyConvex R Ω₂)
    (hne : (Ω₁ ∩ Ω₂).Nonempty) :
    IsVialStronglyConvex R (Ω₁ ∩ Ω₂) :=
  ⟨hΩ₁.pos, hne, hΩ₁.isBounded.subset Set.inter_subset_left,
    fun _ hx _ hy ↦ Set.subset_inter (hΩ₁.spindleSet_subset hx.1 hy.1)
      (hΩ₂.spindleSet_subset hx.2 hy.2)⟩

end SpindleAndStronglyConvex

/-! ### 2. Vial's Quadratic Ball-Inclusion Property -/

section BallInclusion

private lemma norm_sq_combo_sub_center {n : ℕ} (p₁ p₂ c : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ‖((1 - lam) • p₁ + lam • p₂) - c‖ ^ 2 =
      (1 - lam) * ‖p₁ - c‖ ^ 2 + lam * ‖p₂ - c‖ ^ 2 - lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 := by
  have hsub : ((1 - lam) • p₁ + lam • p₂) - c = (1 - lam) • (p₁ - c) + lam • (p₂ - c) := by
    module
  have hdiff : (p₁ - c) - (p₂ - c) = p₁ - p₂ := sub_sub_sub_cancel_right p₁ p₂ c
  rw [hsub, ← hdiff, norm_add_sq_real, norm_sub_sq_real (p₁ - c) (p₂ - c), norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Vial's quadratic ball-inclusion property for Euclidean spindles: for `0 < R`, any points
`p₁, p₂ ∈ EuclideanSpace ℝ (Fin n)`, and `lam ∈ [0, 1]`, the closed Euclidean ball centered at
`(1 - lam) • p₁ + lam • p₂` with radius `lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)` is contained in
`spindleSet R p₁ p₂`. -/
theorem closedBall_combo_subset_spindleSet {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p₁ p₂ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Metric.closedBall ((1 - lam) • p₁ + lam • p₂)
      (lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)) ⊆ spindleSet R p₁ p₂ := by
  intro z hz
  rw [mem_spindleSet_iff]
  intro c hp₁c hp₂c
  let p_lam : EuclideanSpace ℝ (Fin n) := (1 - lam) • p₁ + lam • p₂
  let r_lam : ℝ := lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  rw [Metric.mem_closedBall, dist_eq_norm] at hz hp₁c hp₂c ⊢
  have hp₁_sq : ‖p₁ - c‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp₁c 2
  have hp₂_sq : ‖p₂ - c‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp₂c 2
  have h1 : (1 - lam) * ‖p₁ - c‖ ^ 2 ≤ (1 - lam) * R ^ 2 :=
    mul_le_mul_of_nonneg_left hp₁_sq h1lam
  have h2 : lam * ‖p₂ - c‖ ^ 2 ≤ lam * R ^ 2 :=
    mul_le_mul_of_nonneg_left hp₂_sq hlam0
  have hr_eq : 2 * R * r_lam = lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 :=
    mul_div_cancel₀ _ (by positivity)
  have hplam_sq : ‖p_lam - c‖ ^ 2 ≤ R ^ 2 - 2 * R * r_lam := by
    have hid := norm_sq_combo_sub_center p₁ p₂ c lam
    linarith
  have hr_le_R : 0 ≤ R - r_lam := by
    have h2Rr : 2 * R * r_lam ≤ R ^ 2 := by
      linarith [sq_nonneg ‖p_lam - c‖]
    have hmul : 2 * R * r_lam ≤ 2 * R * R := by
      linarith [sq_nonneg R]
    have hle : r_lam ≤ R := le_of_mul_le_mul_left hmul (by positivity)
    linarith
  have hplam_le_sq : ‖p_lam - c‖ ^ 2 ≤ (R - r_lam) ^ 2 := by
    nlinarith [sq_nonneg r_lam]
  have hplam_le : ‖p_lam - c‖ ≤ R - r_lam := by
    nlinarith [norm_nonneg (p_lam - c)]
  have htri : ‖z - c‖ ≤ ‖z - p_lam‖ + ‖p_lam - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z - p_lam) (p_lam - c)
  linarith

/-- Vial's quadratic ball-inclusion property for strongly convex sets: if `Ω` is Vial strongly
convex with respect to `R`, then for any `p₁, p₂ ∈ Ω` and `lam ∈ [0, 1]`, the closed ball centered
at `(1 - lam) • p₁ + lam • p₂` of radius `lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)` lies in `Ω`.
-/
theorem IsVialStronglyConvex.closedBall_combo_subset {n : ℕ} {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsVialStronglyConvex R Ω)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n)} (hp₁ : p₁ ∈ Ω) (hp₂ : p₂ ∈ Ω)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Metric.closedBall ((1 - lam) • p₁ + lam • p₂)
      (lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)) ⊆ Ω :=
  (closedBall_combo_subset_spindleSet hΩ.pos p₁ p₂ hlam0 hlam1).trans (hΩ.spindleSet_subset hp₁ hp₂)

/-- Every Vial strongly convex set is strictly convex (`Convex.IsStrictlyConvexSet`): every open
segment point between distinct points of `Ω` is the center of a positive-radius ball in `Ω`. -/
theorem IsVialStronglyConvex.isStrictlyConvexSet {n : ℕ} {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsVialStronglyConvex R Ω) :
    Convex.IsStrictlyConvexSet Ω := by
  refine ⟨hΩ.convex, fun u hu v hv huv t ht0 ht1 ↦ ?_⟩
  let lam : ℝ := 1 - t
  have hlam0 : 0 < lam := sub_pos.mpr ht1
  have hlam1 : 0 < 1 - lam := by
    dsimp only [lam]
    linarith
  have hdiff_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  let r_lam : ℝ := lam * (1 - lam) * ‖u - v‖ ^ 2 / (2 * R)
  have hr_pos : 0 < r_lam := div_pos (mul_pos (mul_pos hlam0 hlam1) hdiff_pos)
    (mul_pos zero_lt_two hΩ.pos)
  have hcomb : t • u + (1 - t) • v = (1 - lam) • u + lam • v := by
    dsimp only [lam]
    module
  rw [hcomb]
  refine mem_interior.mpr ⟨Metric.ball ((1 - lam) • u + lam • v) r_lam,
    Metric.ball_subset_closedBall.trans
      (hΩ.closedBall_combo_subset hu hv hlam0.le (by dsimp only [lam]; linarith)),
    Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩

end BallInclusion

/-! ### 3. Single-Valued Euclidean Metric Projection -/

section EuclideanProj

/-- The single-valued Euclidean projection `P_Ω(x)` of `x ∈ EuclideanSpace ℝ (Fin n)` onto `Ω`,
defined as the generalized projection `Convex.generalizedProj (fun z ↦ ‖z‖) Ω x` with respect to
the Euclidean norm. -/
@[expose, nolint defsWithUnderscore]
def euclideanProj {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Convex.generalizedProj (fun z ↦ ‖z‖) Ω x

/-- Definitional unfolding of `euclideanProj`. -/
theorem euclideanProj_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProj Ω x = Convex.generalizedProj (fun z ↦ ‖z‖) Ω x := rfl

/-- For any nonempty closed convex set `Ω` in `EuclideanSpace ℝ (Fin n)`, the Euclidean projection
`euclideanProj Ω x` belongs to `Ω`. -/
theorem euclideanProj_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProj Ω x ∈ Ω := by
  obtain ⟨p, hp, _⟩ := Convex.existsUnique_isMinOn_norm_sub hΩ_ne hΩ_cl hΩ_conv x
  exact Convex.generalizedProj_mem ⟨p, hp⟩

/-- For any nonempty closed convex set `Ω` in `EuclideanSpace ℝ (Fin n)`, the residual norm
`‖x - euclideanProj Ω x‖` equals `Metric.infDist x Ω`. -/
theorem norm_sub_euclideanProj_eq_infDist {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - euclideanProj Ω x‖ = Metric.infDist x Ω := by
  obtain ⟨q, hq, _⟩ := Convex.existsUnique_isMinOn_norm_sub hΩ_ne hΩ_cl hΩ_conv x
  have hex : ∃ p ∈ Ω, IsMinOn (fun y ↦ ‖x - y‖) Ω p := ⟨q, hq⟩
  have hp_mem : euclideanProj Ω x ∈ Ω := Convex.generalizedProj_mem hex
  have hp_min : IsMinOn (fun y ↦ ‖x - y‖) Ω (euclideanProj Ω x) :=
    Convex.isMinOn_sub_generalizedProj hex
  refine le_antisymm ?_ ?_
  · exact (Metric.le_infDist hΩ_ne).mpr fun y hy ↦ by
      rw [dist_eq_norm]
      exact hp_min hy
  · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp_mem

/-- Variational-inequality characterization of the Euclidean projection onto a nonempty closed
convex set `Ω`: `p = euclideanProj Ω x` if and only if `p ∈ Ω` and
`inner ℝ (x - p) (y - p) ≤ 0` for all `y ∈ Ω`. -/
theorem eq_euclideanProj_iff_inner_le_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = euclideanProj Ω x ↔ p ∈ Ω ∧ ∀ y ∈ Ω, inner ℝ (x - p) (y - p) ≤ 0 :=
  Convex.eq_generalizedProj_norm_iff_inner_le_zero hΩ_ne hΩ_cl hΩ_conv

/-- Minimum-distance characterization of the Euclidean projection onto a nonempty closed convex set
`Ω`: `p = euclideanProj Ω x` if and only if `p ∈ Ω` and `‖x - p‖ = Metric.infDist x Ω`. -/
theorem eq_euclideanProj_iff_norm_eq_infDist {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = euclideanProj Ω x ↔ p ∈ Ω ∧ ‖x - p‖ = Metric.infDist x Ω := by
  obtain ⟨q, hq, _⟩ := Convex.existsUnique_isMinOn_norm_sub hΩ_ne hΩ_cl hΩ_conv x
  rw [euclideanProj_def,
    Convex.eq_generalizedProj_iff_isMinOn Convex.isStronglyQuasiconvex_norm hΩ_conv ⟨q, hq⟩]
  refine and_congr_right fun hp ↦ ⟨fun hmin ↦ ?_, fun heq y hy ↦ ?_⟩
  · refine le_antisymm ((Metric.le_infDist hΩ_ne).mpr fun y hy ↦ ?_) ?_
    · rw [dist_eq_norm]
      exact hmin hy
    · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp
  · change ‖x - p‖ ≤ ‖x - y‖
    rw [heq, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy

/-- Every point `x ∈ Ω` of a convex set is fixed by `euclideanProj Ω`. -/
theorem euclideanProj_eq_self_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    euclideanProj Ω x = x :=
  Convex.generalizedProj_eq_self_of_mem norm_nonneg norm_zero Convex.isStronglyQuasiconvex_norm
    hΩ_conv hx

/-- Nonexpansiveness (`1`-Lipschitz property) of the Euclidean projection onto a nonempty closed
convex set `Ω`: `‖euclideanProj Ω x - euclideanProj Ω y‖ ≤ ‖x - y‖` for all `x, y`. -/
theorem norm_euclideanProj_sub_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanProj Ω x - euclideanProj Ω y‖ ≤ ‖x - y‖ := by
  set p := euclideanProj Ω x
  set q := euclideanProj Ω y
  obtain ⟨hp, hp_var⟩ := (eq_euclideanProj_iff_inner_le_zero hΩ_ne hΩ_cl hΩ_conv).mp rfl
  obtain ⟨hq, hq_var⟩ := (eq_euclideanProj_iff_inner_le_zero hΩ_ne hΩ_cl hΩ_conv).mp rfl
  have h1 : inner ℝ (x - p) (q - p) ≤ 0 := hp_var q hq
  have h2 : inner ℝ (y - q) (p - q) ≤ 0 := hq_var p hp
  have hsum : inner ℝ (x - y) (p - q) - ‖p - q‖ ^ 2 ≥ 0 := by
    have hq_sub : q - p = -(p - q) := (neg_sub p q).symm
    rw [hq_sub, inner_neg_right] at h1
    have hdiff : (x - p) - (y - q) = (x - y) - (p - q) := by abel
    have hlin : inner ℝ ((x - p) - (y - q)) (p - q) ≥ 0 := by
      rw [inner_sub_left]
      linarith
    rwa [hdiff, inner_sub_left, real_inner_self_eq_norm_sq] at hlin
  have hcs : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    linarith [real_inner_le_norm (x - y) (p - q)]
  rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h0 | hpos
  · linarith [norm_nonneg (x - y)]
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hcs) hpos

/-- Explicit radial formula for the Euclidean projection onto `Metric.closedBall c R` (`0 < R`) at
any point `x` with `R ≤ ‖x - c‖`:
`euclideanProj (Metric.closedBall c R) x = c + (R / ‖x - c‖) • (x - c)`. -/
theorem euclideanProj_closedBall_of_le {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : R ≤ ‖x - c‖) :
    euclideanProj (Metric.closedBall c R) x = c + (R / ‖x - c‖) • (x - c) := by
  have hpos : 0 < ‖x - c‖ := hR.trans_le hx
  let p : EuclideanSpace ℝ (Fin n) := c + (R / ‖x - c‖) • (x - c)
  symm
  refine (eq_euclideanProj_iff_norm_eq_infDist
    (Metric.nonempty_closedBall.mpr hR.le) Metric.isClosed_closedBall (convex_closedBall c R)).mpr
    ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hp_sub : p - c = (R / ‖x - c‖) • (x - c) := add_sub_cancel_left c _
    rw [hp_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le),
      div_mul_cancel₀ R hpos.ne']
  · rw [infDist_closedBall_eq_max c hR.le x, max_eq_left (sub_nonneg.mpr hx)]
    have hxp : x - p = (1 - R / ‖x - c‖) • (x - c) := by
      dsimp only [p]
      module
    have hcoeff : 0 ≤ 1 - R / ‖x - c‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hx)
    rw [hxp, norm_smul, Real.norm_of_nonneg hcoeff, sub_mul, one_mul, div_mul_cancel₀ R hpos.ne']

/-- Explicit radial formula for the Euclidean projection onto `Metric.closedBall 0 R` (`0 < R`) at
any point `x` with `R ≤ ‖x‖`: `euclideanProj (Metric.closedBall 0 R) x = (R / ‖x‖) • x`. -/
theorem euclideanProj_closedBall_zero_of_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R ≤ ‖x‖) :
    euclideanProj (Metric.closedBall 0 R) x = (R / ‖x‖) • x := by
  simpa only [sub_zero, zero_add] using
    euclideanProj_closedBall_of_le (0 : EuclideanSpace ℝ (Fin n)) hR
      (by simpa only [sub_zero] using hx)

end EuclideanProj

/-! ### 4. Sphere Strong Quasiconvexity Estimate for Strongly Convex Sets -/

section SphereDistanceEstimate

/-- Quantitative sphere-chord strong quasiconvexity inequality for the Euclidean distance to a
compact Vial `R`-strongly convex set `Ω`: if `Metric.sphere 0 r` (`r > 0`) is disjoint from `Ω` and
the Euclidean projection satisfies `c₀ * ‖x₁ - x₂‖ ≤ ‖euclideanProj Ω x₁ - euclideanProj Ω x₂‖` on
`Metric.sphere 0 r` (`c₀ > 0`), then there exists `c ∈ (0, c₀]` such that along every open segment
between `x₁, x₂ ∈ Metric.sphere 0 r`, `Metric.infDist` satisfies the quadratic modulus bound with
constant `σ = c ^ 2 / R`. -/
theorem infDist_combo_le_on_sphere_of_isVialStronglyConvex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R r c₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_sc : IsVialStronglyConvex R Ω) (hr : 0 < r)
    (hdisj : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r ∩ Ω = ∅) (hc₀ : 0 < c₀)
    (hmr : ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        c₀ * ‖x₁ - x₂‖ ≤ ‖euclideanProj Ω x₁ - euclideanProj Ω x₂‖) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧
      ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
          ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
            Metric.infDist ((1 - lam) • x₁ + lam • x₂) Ω ≤
              max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) -
                (c ^ 2 / R) / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r).eq_empty_or_nonempty with hemp | hS_ne
  · refine ⟨c₀, hc₀, le_rfl, fun x₁ hx₁ ↦ ?_⟩
    rw [hemp] at hx₁
    exact False.elim hx₁
  · have hR : 0 < R := hΩ_sc.pos
    have hΩ_ne : Ω.Nonempty := hΩ_sc.nonempty
    have hΩ_cl : IsClosed Ω := hΩ_comp.isClosed
    have hΩ_conv : Convex ℝ Ω := hΩ_sc.convex
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 r
    obtain ⟨y₀, hy₀S, hy₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).exists_isMinOn hS_ne
        (Metric.continuous_infDist_pt Ω).continuousOn
    let δ : ℝ := Metric.infDist y₀ Ω
    have hy₀_notMem : y₀ ∉ Ω := fun hy₀Ω ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj y₀ ⟨hy₀S, hy₀Ω⟩
    have hδ_pos : 0 < δ := by
      have hp_mem : euclideanProj Ω y₀ ∈ Ω := euclideanProj_mem hΩ_ne hΩ_cl hΩ_conv y₀
      have hne_proj : y₀ - euclideanProj Ω y₀ ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hy₀_notMem (heq ▸ hp_mem)
      dsimp only [δ]
      rw [← norm_sub_euclideanProj_eq_infDist hΩ_ne hΩ_cl hΩ_conv y₀]
      exact norm_pos_iff.mpr hne_proj
    have hδ_le : ∀ y ∈ S, δ ≤ Metric.infDist y Ω := fun y hy ↦ hy₀_min hy
    let q : ℝ := 2 * R * δ / r ^ 2
    have hq_pos : 0 < q := div_pos (mul_pos (mul_pos zero_lt_two hR) hδ_pos) (sq_pos_of_pos hr)
    let c : ℝ := min c₀ (Real.sqrt q)
    have hc_pos : 0 < c := lt_min hc₀ (Real.sqrt_pos.mpr hq_pos)
    have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
    have hc_sq_le : c ^ 2 ≤ q := by
      have hc_le_sqrt : c ≤ Real.sqrt q := min_le_right _ _
      calc
        c ^ 2 ≤ (Real.sqrt q) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le_sqrt 2
        _ = q := Real.sq_sqrt hq_pos.le
    have hsigma_r_le_delta : (c ^ 2 / R) / 2 * r ^ 2 ≤ δ := by
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      have hmul : c ^ 2 * r ^ 2 ≤ 2 * R * δ := by
        calc
          c ^ 2 * r ^ 2 ≤ q * r ^ 2 := mul_le_mul_of_nonneg_right hc_sq_le hr2_pos.le
          _ = 2 * R * δ := div_mul_cancel₀ _ hr2_pos.ne'
      have hrew : (c ^ 2 / R) / 2 * r ^ 2 = c ^ 2 * r ^ 2 / (2 * R) := by ring
      rw [hrew, div_le_iff₀ (mul_pos zero_lt_two hR)]
      linarith
    refine ⟨c, hc_pos, hc_le_c₀, fun x₁ hx₁ x₂ hx₂ lam hlam ↦ ?_⟩
    have hlam0 : 0 < lam := hlam.1
    have hlam1 : 0 < 1 - lam := sub_pos.mpr hlam.2
    let p₁ : EuclideanSpace ℝ (Fin n) := euclideanProj Ω x₁
    let p₂ : EuclideanSpace ℝ (Fin n) := euclideanProj Ω x₂
    let x_lam : EuclideanSpace ℝ (Fin n) := (1 - lam) • x₁ + lam • x₂
    let p_lam : EuclideanSpace ℝ (Fin n) := (1 - lam) • p₁ + lam • p₂
    let r_lam : ℝ := lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 / (2 * R)
    have hp₁ : p₁ ∈ Ω := euclideanProj_mem hΩ_ne hΩ_cl hΩ_conv x₁
    have hp₂ : p₂ ∈ Ω := euclideanProj_mem hΩ_ne hΩ_cl hΩ_conv x₂
    have hball_sub : Metric.closedBall p_lam r_lam ⊆ Ω :=
      hΩ_sc.closedBall_combo_subset hp₁ hp₂ hlam0.le hlam.2.le
    have hc_mr : c * ‖x₁ - x₂‖ ≤ ‖p₁ - p₂‖ := by
      calc
        c * ‖x₁ - x₂‖ ≤ c₀ * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right hc_le_c₀ (norm_nonneg _)
        _ ≤ ‖p₁ - p₂‖ := hmr x₁ hx₁ x₂ hx₂
    have hmod_le_rlam : (c ^ 2 / R) / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 ≤ r_lam := by
      have hsq_mr : c ^ 2 * ‖x₁ - x₂‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
        simpa only [mul_pow] using
          pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg _)) hc_mr 2
      have hnum : lam * (1 - lam) * (c ^ 2 * ‖x₁ - x₂‖ ^ 2) ≤
          lam * (1 - lam) * ‖p₁ - p₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_mr (mul_pos hlam0 hlam1).le
      have hdiv : lam * (1 - lam) * (c ^ 2 * ‖x₁ - x₂‖ ^ 2) / (2 * R) ≤ r_lam :=
        div_le_div_of_nonneg_right hnum (mul_pos zero_lt_two hR).le
      have hrew : (c ^ 2 / R) / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 =
          lam * (1 - lam) * (c ^ 2 * ‖x₁ - x₂‖ ^ 2) / (2 * R) := by ring
      rwa [hrew]
    by_cases hx_lam : x_lam ∈ Ω
    · rw [Metric.infDist_zero_of_mem hx_lam]
      have hx₁_norm : ‖x₁‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx₁
      have hx₂_norm : ‖x₂‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx₂
      have hdiff_le : ‖x₁ - x₂‖ ≤ 2 * r := by
        calc
          ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le x₁ x₂
          _ = 2 * r := by linarith
      have hdiff_sq_le : ‖x₁ - x₂‖ ^ 2 ≤ 4 * r ^ 2 := by
        calc
          ‖x₁ - x₂‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
          _ = 4 * r ^ 2 := by ring
      have hlam_prod : lam * (1 - lam) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (lam - 1 / 2)]
      have hprod_le : lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 ≤ r ^ 2 := by
        calc
          lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 ≤ (1 / 4) * (4 * r ^ 2) :=
            mul_le_mul hlam_prod hdiff_sq_le (sq_nonneg _) (by positivity)
          _ = r ^ 2 := by ring
      have hmod_le_delta : (c ^ 2 / R) / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 ≤ δ := by
        have h1 : (c ^ 2 / R) / 2 * (lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2) ≤
            (c ^ 2 / R) / 2 * r ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
        linarith
      have hdelta_max : δ ≤ max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) :=
        (hδ_le x₁ hx₁).trans (le_max_left _ _)
      linarith
    · have hr_nonneg : 0 ≤ r_lam :=
        div_nonneg (mul_nonneg (mul_pos hlam0 hlam1).le (sq_nonneg _)) (mul_pos zero_lt_two hR).le
      have hx_not_ball : x_lam ∉ Metric.closedBall p_lam r_lam :=
        fun hmem ↦ hx_lam (hball_sub hmem)
      have hgt_rlam : r_lam < ‖x_lam - p_lam‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_not_ball
        exact hx_not_ball
      have hdist_le_ball : Metric.infDist x_lam Ω ≤
          Metric.infDist x_lam (Metric.closedBall p_lam r_lam) :=
        Metric.infDist_le_infDist_of_subset hball_sub
          ⟨p_lam, Metric.mem_closedBall_self hr_nonneg⟩
      have hball_dist : Metric.infDist x_lam (Metric.closedBall p_lam r_lam) =
          ‖x_lam - p_lam‖ - r_lam := by
        rw [infDist_closedBall_eq_max p_lam hr_nonneg x_lam,
          max_eq_left (sub_nonneg.mpr hgt_rlam.le)]
      have hcomb_diff : x_lam - p_lam = (1 - lam) • (x₁ - p₁) + lam • (x₂ - p₂) := by
        dsimp only [x_lam, p_lam]
        module
      have htri_max : ‖x_lam - p_lam‖ ≤ max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) := by
        calc
          ‖x_lam - p_lam‖ = ‖(1 - lam) • (x₁ - p₁) + lam • (x₂ - p₂)‖ :=
            congrArg norm hcomb_diff
          _ ≤ ‖(1 - lam) • (x₁ - p₁)‖ + ‖lam • (x₂ - p₂)‖ := norm_add_le _ _
          _ = (1 - lam) * ‖x₁ - p₁‖ + lam * ‖x₂ - p₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam1.le, Real.norm_of_nonneg hlam0.le]
          _ = (1 - lam) * Metric.infDist x₁ Ω + lam * Metric.infDist x₂ Ω := by
            rw [norm_sub_euclideanProj_eq_infDist hΩ_ne hΩ_cl hΩ_conv x₁,
              norm_sub_euclideanProj_eq_infDist hΩ_ne hΩ_cl hΩ_conv x₂]
          _ ≤ (1 - lam) * max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) +
              lam * max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam1.le)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0.le)
          _ = max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) := by ring
      linarith

/-- Existential `σ > 0` form of the sphere-chord strong quasiconvexity inequality for the Euclidean
distance to a compact Vial `R`-strongly convex set `Ω` disjoint from `Metric.sphere 0 r`. -/
theorem exists_sigma_infDist_combo_le_on_sphere_of_isVialStronglyConvex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R r c₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_sc : IsVialStronglyConvex R Ω) (hr : 0 < r)
    (hdisj : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r ∩ Ω = ∅) (hc₀ : 0 < c₀)
    (hmr : ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        c₀ * ‖x₁ - x₂‖ ≤ ‖euclideanProj Ω x₁ - euclideanProj Ω x₂‖) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
          ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
            Metric.infDist ((1 - lam) • x₁ + lam • x₂) Ω ≤
              max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) -
                σ / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  obtain ⟨c, hc_pos, _, hbound⟩ :=
    infDist_combo_le_on_sphere_of_isVialStronglyConvex hΩ_comp hΩ_sc hr hdisj hc₀ hmr
  exact ⟨c ^ 2 / R, div_pos (sq_pos_of_pos hc_pos) hΩ_sc.pos, hbound⟩

end SphereDistanceEstimate

/-! ### 5. Radial Sphere Specialization on Closed Euclidean Balls -/

section BallSphereSpecialization

/-- For `0 < R ≤ r` and any `x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r`, the Euclidean
projection of `x` onto `Metric.closedBall 0 R` is `(R / r) • x`. -/
theorem euclideanProj_closedBall_zero_on_sphere {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) :
    euclideanProj (Metric.closedBall 0 R) x = (R / r) • x := by
  have hx_norm : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  rw [euclideanProj_closedBall_zero_of_le hR (hRr.trans_eq hx_norm.symm), hx_norm]

/-- For `0 < R ≤ r` and any `x₁, x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r`, the Euclidean
projections onto `Metric.closedBall 0 R` scale pairwise distances by the exact factor `R / r`
(`‖P_Ω(x₁) - P_Ω(x₂)‖ = (R / r) * ‖x₁ - x₂‖`). -/
theorem norm_euclideanProj_sub_closedBall_zero_on_sphere {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r)
    (hx₂ : x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) :
    ‖euclideanProj (Metric.closedBall 0 R) x₁ -
      euclideanProj (Metric.closedBall 0 R) x₂‖ = (R / r) * ‖x₁ - x₂‖ := by
  have hr : 0 < r := hR.trans_le hRr
  rw [euclideanProj_closedBall_zero_on_sphere hR hRr hx₁,
    euclideanProj_closedBall_zero_on_sphere hR hRr hx₂, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le hr.le)]

/-- Concrete instantiation of `infDist_combo_le_on_sphere_of_isVialStronglyConvex` on the closed
Euclidean ball `Metric.closedBall 0 R` for `0 < R < r`, with sphere projection lower-bound constant
`c₀ = R / r`. -/
theorem infDist_combo_le_on_sphere_closedBall_zero {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hRr : R < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ R / r ∧
      ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
          ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
            Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤
              max (Metric.infDist x₁ (Metric.closedBall 0 R))
                  (Metric.infDist x₂ (Metric.closedBall 0 R)) -
                (c ^ 2 / R) / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  have hr : 0 < r := hR.trans hRr
  have hdisj : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.closedBall 0 R = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_eq hx_le
    linarith
  refine infDist_combo_le_on_sphere_of_isVialStronglyConvex
    (isCompact_closedBall 0 R) (isVialStronglyConvex_closedBall 0 hR) hr hdisj (div_pos hR hr)
    fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [norm_euclideanProj_sub_closedBall_zero_on_sphere hR hRr.le hx₁ hx₂]

/-- Non-vacuous positive-dimensional witness on `EuclideanSpace ℝ (Fin (n + 1))` (`0 < R < r`):
`Metric.sphere 0 r` contains distinct antipodal points `r • e₀` and `-r • e₀` outside
`Metric.closedBall 0 R` whose Euclidean projections satisfy the sharp scaling law with positive
separation `2 * R`. -/
theorem exists_distinct_sphere_pair_closedBall_zero {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hRr : R < r) :
    ∃ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ∃ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        x₁ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∧
        x₂ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∧
        x₁ ≠ x₂ ∧
        ‖euclideanProj (Metric.closedBall 0 R) x₁ -
          euclideanProj (Metric.closedBall 0 R) x₂‖ = 2 * R := by
  have hr : 0 < r := hR.trans hRr
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let x₁ : EuclideanSpace ℝ (Fin (n + 1)) := r • e
  let x₂ : EuclideanSpace ℝ (Fin (n + 1)) := (-r) • e
  have hx₁_norm : ‖x₁‖ = r := by
    rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hx₂_norm : ‖x₂‖ = r := by
    rw [norm_smul, he_norm, mul_one, norm_neg, Real.norm_of_nonneg hr.le]
  have hx₁S : x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
    simpa [Metric.mem_sphere, dist_zero_right] using hx₁_norm
  have hx₂S : x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
    simpa [Metric.mem_sphere, dist_zero_right] using hx₂_norm
  have hdiff_norm : ‖x₁ - x₂‖ = 2 * r := by
    have hsub : x₁ - x₂ = (2 * r) • e := by
      dsimp only [x₁, x₂]
      module
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨x₁, hx₁S, x₂, hx₂S, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hx₁_norm]
    exact not_le.mpr hRr
  · rw [Metric.mem_closedBall, dist_zero_right, hx₂_norm]
    exact not_le.mpr hRr
  · intro heq
    rw [heq, sub_self, norm_zero] at hdiff_norm
    linarith
  · rw [norm_euclideanProj_sub_closedBall_zero_on_sphere hR hRr.le hx₁S hx₂S, hdiff_norm]
    field_simp [hr.ne']

end BallSphereSpecialization

/-! ### 6. Failure of Uniform Projection Lower Bounds on Exterior Neighborhoods -/

section ExteriorNeighborhoodCounterexample

/-- For any `R > 0`, any point `x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R`, and any
neighborhood `U ∈ nhds x₀`, there exist two distinct points `x₁, x₂ ∈ U` lying outside
`Metric.closedBall 0 R` (along the ray through `x₀`) whose Euclidean projections onto
`Metric.closedBall 0 R` coincide. -/
theorem exists_pair_in_nhds_outside_closedBall_projection_eq {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ nhds x₀) :
    ∃ x₁ ∈ U, ∃ x₂ ∈ U,
      x₁ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      x₂ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      x₁ ≠ x₂ ∧
      euclideanProj (Metric.closedBall 0 R) x₁ = euclideanProj (Metric.closedBall 0 R) x₂ := by
  have hx₀_gt : R < ‖x₀‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx₀
    exact hx₀
  have hx₀_pos : 0 < ‖x₀‖ := hR.trans hx₀_gt
  let δ : ℝ := ‖x₀‖ - R
  have hδ_pos : 0 < δ := sub_pos.mpr hx₀_gt
  obtain ⟨ρ, hρ_pos, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min ρ δ / 2
  have hmin_pos : 0 < min ρ δ := lt_min hρ_pos hδ_pos
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt_ρ : ε < ρ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hε_lt_δ : ε < δ := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  let u : EuclideanSpace ℝ (Fin n) := ‖x₀‖⁻¹ • x₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
  have hu_scale : ‖x₀‖ • u = x₀ := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hx₀_pos.ne', one_smul]
  let x₁ : EuclideanSpace ℝ (Fin n) := (‖x₀‖ - ε) • u
  let x₂ : EuclideanSpace ℝ (Fin n) := (‖x₀‖ + ε) • u
  have hr₁ : R < ‖x₀‖ - ε := by
    dsimp only [δ] at hε_lt_δ
    linarith
  have hr₂ : R < ‖x₀‖ + ε := by linarith
  have hx₁_norm : ‖x₁‖ = ‖x₀‖ - ε := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hR.trans hr₁).le]
  have hx₂_norm : ‖x₂‖ = ‖x₀‖ + ε := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hR.trans hr₂).le]
  have hx₁U : x₁ ∈ U := by
    refine hball_U ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₁ - x₀ = (-ε) • u := by
      calc
        x₁ - x₀ = (‖x₀‖ - ε) • u - ‖x₀‖ • u := by rw [hu_scale]
        _ = (-ε) • u := by module
    rw [hsub, norm_smul, hu_norm, mul_one, norm_neg, Real.norm_of_nonneg hε_pos.le]
    exact hε_lt_ρ
  have hx₂U : x₂ ∈ U := by
    refine hball_U ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₂ - x₀ = ε • u := by
      calc
        x₂ - x₀ = (‖x₀‖ + ε) • u - ‖x₀‖ • u := by rw [hu_scale]
        _ = ε • u := by module
    rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hε_pos.le]
    exact hε_lt_ρ
  have hproj₁ : euclideanProj (Metric.closedBall 0 R) x₁ = R • u := by
    rw [euclideanProj_closedBall_zero_of_le hR (hx₁_norm.symm ▸ hr₁.le), hx₁_norm]
    dsimp only [x₁]
    rw [smul_smul, div_mul_cancel₀ R (hR.trans hr₁).ne']
  have hproj₂ : euclideanProj (Metric.closedBall 0 R) x₂ = R • u := by
    rw [euclideanProj_closedBall_zero_of_le hR (hx₂_norm.symm ▸ hr₂.le), hx₂_norm]
    dsimp only [x₂]
    rw [smul_smul, div_mul_cancel₀ R (hR.trans hr₂).ne']
  refine ⟨x₁, hx₁U, x₂, hx₂U, ?_, ?_, ?_, hproj₁.trans hproj₂.symm⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hx₁_norm]
    exact not_le.mpr hr₁
  · rw [Metric.mem_closedBall, dist_zero_right, hx₂_norm]
    exact not_le.mpr hr₂
  · intro heq
    have hnorm_eq : ‖x₁‖ = ‖x₂‖ := congrArg norm heq
    linarith

/-- For any point `x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` outside the closed unit
ball and any neighborhood `U ∈ nhds x₀`, there exist two distinct points `x₁, x₂ ∈ U` lying outside
`Metric.closedBall 0 1` that have identical Euclidean projection onto `Metric.closedBall 0 1`. -/
theorem exists_pair_in_nhds_outside_unitBall_projection_eq {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ nhds x₀) :
    ∃ x₁ ∈ U, ∃ x₂ ∈ U,
      x₁ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      x₂ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      x₁ ≠ x₂ ∧
      euclideanProj (Metric.closedBall 0 1) x₁ = euclideanProj (Metric.closedBall 0 1) x₂ :=
  exists_pair_in_nhds_outside_closedBall_projection_eq zero_lt_one hx₀ hU

/-- No positive constant `c > 0` can satisfy the uniform projection lower bound
`c * ‖x₁ - x₂‖ ≤ ‖P_Ω(x₁) - P_Ω(x₂)‖` for `Ω = Metric.closedBall 0 R` (`R > 0`) on any neighborhood
`U ∈ nhds x₀` of a point `x₀ ∉ Metric.closedBall 0 R`. -/
theorem not_exists_pos_projection_lower_bound_on_nhds_closedBall {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ nhds x₀) :
    ¬ ∃ c > (0 : ℝ), ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      c * ‖x₁ - x₂‖ ≤
        ‖euclideanProj (Metric.closedBall 0 R) x₁ -
          euclideanProj (Metric.closedBall 0 R) x₂‖ := by
  rintro ⟨c, hc_pos, hbound⟩
  obtain ⟨x₁, hx₁U, x₂, hx₂U, _, _, hne, hproj⟩ :=
    exists_pair_in_nhds_outside_closedBall_projection_eq hR hx₀ hU
  have hle := hbound x₁ hx₁U x₂ hx₂U
  rw [hproj, sub_self, norm_zero] at hle
  have hpos : 0 < c * ‖x₁ - x₂‖ := mul_pos hc_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith

/-- On any neighborhood `U ∈ nhds x₀` of an exterior point
`x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` outside the closed unit ball, no positive
constant `c > 0` satisfies `c * ‖x₁ - x₂‖ ≤ ‖P_Ω(x₁) - P_Ω(x₂)‖` (`Ω = Metric.closedBall 0 1`) for
all `x₁, x₂ ∈ U`. -/
theorem not_exists_pos_projection_lower_bound_on_nhds {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ nhds x₀) :
    ¬ ∃ c > (0 : ℝ), ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      c * ‖x₁ - x₂‖ ≤
        ‖euclideanProj (Metric.closedBall 0 1) x₁ -
          euclideanProj (Metric.closedBall 0 1) x₂‖ :=
  not_exists_pos_projection_lower_bound_on_nhds_closedBall zero_lt_one hx₀ hU

end ExteriorNeighborhoodCounterexample

end Papers.arxiv_2605_25614
