module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hilbert and Funk Geometry on Polytopes in `ℝ^d`

Core geometric definitions from Section 2 (`sec:prelim`, `sec:hilbert-def`) of Acharya, Gezalyan,
and Mount, *Classifiers in High Dimensional Hilbert Metrics* (`arXiv:2601.13410`).

We represent points in `ℝ^d` as `EuclideanSpace ℝ (Fin d)` and hyperplanes as affine functionals
`L : (w, c)` with `w ≠ 0`, `f_L(x) = ⟪w, x⟫ + c`. Given `m` bounding hyperplanes `L₁, ..., L_m`,
the polytope domain `Ω = cl (⋂ i, L_i⁺)` is assumed bounded and full-dimensional
(`(⋂ i, L_i⁺).Nonempty`). We define the chord endpoints along rays from `p` through `q`, the
geometric Funk, reverse-Funk, and Hilbert distances (Eqs. (1)–(3)), and the corresponding closed
metric balls.

## Main definitions

* `Papers.arxiv_2601_13410.Hyperplane`: oriented hyperplane `L : (w, c)` in `ℝ^d` with `w ≠ 0`.
* `Papers.arxiv_2601_13410.PolytopeDomain`: bounded full-dimensional polytope `Ω(ℒ)` given by
  `m` hyperplanes `L_i`.
* `Papers.arxiv_2601_13410.PolytopeDomain.rayExitParam`,
  `Papers.arxiv_2601_13410.PolytopeDomain.rayExitPoint`: the ray exit parameter and boundary
  point `q'` on `∂Ω` along the ray `p → q`.
* `Papers.arxiv_2601_13410.PolytopeDomain.funkDist`,
  `Papers.arxiv_2601_13410.PolytopeDomain.revFunkDist`,
  `Papers.arxiv_2601_13410.PolytopeDomain.hilbertDist`: the Funk, reverse-Funk, and Hilbert
  distances on `Ω`.
* `Papers.arxiv_2601_13410.PolytopeDomain.funkBall`,
  `Papers.arxiv_2601_13410.PolytopeDomain.revFunkBall`,
  `Papers.arxiv_2601_13410.PolytopeDomain.hilbertBall`: closed metric balls of radius `r ≥ 0`.
-/

public section

namespace Papers.arxiv_2601_13410

open Set Metric Real
open scoped RealInnerProductSpace

/-- A `(d - 1)`-dimensional oriented hyperplane `L : (w, c)` in `ℝ^d`, representing the affine
functional `f_L(x) = ⟪w, x⟫ + c` with nonzero normal vector `w`. -/
@[ext]
structure Hyperplane (d : ℕ) where
  /-- Normal vector `w ∈ ℝ^d`. -/
  normal : EuclideanSpace ℝ (Fin d)
  /-- Affine offset `c ∈ ℝ`. -/
  offset : ℝ
  /-- Nondegeneracy: `w ≠ 0` so `{x | ⟪w, x⟫ + c = 0}` is a `(d - 1)`-flat. -/
  normal_ne_zero : normal ≠ 0

namespace Hyperplane

variable {d : ℕ}

/-- Affine functional `f_L(x) = ⟪w, x⟫ + c` associated to hyperplane `L`. -/
noncomputable def eval (L : Hyperplane d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪L.normal, x⟫ + L.offset

theorem eval_eq (L : Hyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    L.eval x = ⟪L.normal, x⟫ + L.offset := by rfl

/-- The hyperplane locus `{x | f_L(x) = 0}`. -/
def zeroSet (L : Hyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | L.eval x = 0}

theorem mem_zeroSet_iff (L : Hyperplane d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.zeroSet ↔ L.eval x = 0 := by rfl

/-- The open positive half-space `L⁺ = {x | f_L(x) > 0}`. -/
def posHalfSpace (L : Hyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < L.eval x}

theorem mem_posHalfSpace_iff (L : Hyperplane d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.posHalfSpace ↔ 0 < L.eval x := by rfl

/-- The closed positive half-space `{x | f_L(x) ≥ 0}`. -/
def closedPosHalfSpace (L : Hyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ L.eval x}

theorem mem_closedPosHalfSpace_iff (L : Hyperplane d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.closedPosHalfSpace ↔ 0 ≤ L.eval x := by rfl

/-- The open negative half-space `L⁻ = {x | f_L(x) < 0}`. -/
def negHalfSpace (L : Hyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | L.eval x < 0}

theorem mem_negHalfSpace_iff (L : Hyperplane d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.negHalfSpace ↔ L.eval x < 0 := by rfl

/-- The closed negative half-space `{x | f_L(x) ≤ 0}`. -/
def closedNegHalfSpace (L : Hyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | L.eval x ≤ 0}

theorem mem_closedNegHalfSpace_iff (L : Hyperplane d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.closedNegHalfSpace ↔ L.eval x ≤ 0 := by rfl

/-- Perpendicular Euclidean distance `d(p, L) = |f_L(p)| / ‖w‖` from `p` to hyperplane `L`. -/
noncomputable def euclidDist (L : Hyperplane d) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |L.eval p| / ‖L.normal‖

/-- The affine map `x ↦ f_L(x)` as a Mathlib `AffineMap`. -/
noncomputable def toAffineMap (L : Hyperplane d) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun := L.eval
  linear := (innerSL ℝ L.normal).toLinearMap
  map_vadd' p v := by
    simp only [eval, vadd_eq_add, inner_add_right, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    ring

@[simp]
theorem toAffineMap_apply (L : Hyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    L.toAffineMap x = L.eval x := by rfl

@[fun_prop]
theorem continuous_eval (L : Hyperplane d) : Continuous L.eval :=
  (continuous_const.inner continuous_id).add continuous_const

theorem eval_add_smul (L : Hyperplane d) (p v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    L.eval (p + t • v) = L.eval p + t * ⟪L.normal, v⟫ := by
  simp only [eval, inner_add_right, inner_smul_right]
  ring

theorem eval_line (L : Hyperplane d) (p q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    L.eval (p + t • (q - p)) = L.eval p + t * (L.eval q - L.eval p) := by
  simp only [eval, inner_add_right, inner_smul_right, inner_sub_right]
  ring

theorem eval_convexCombo (L : Hyperplane d) (p q : EuclideanSpace ℝ (Fin d)) (a b : ℝ)
    (hab : a + b = 1) :
    L.eval (a • p + b • q) = a * L.eval p + b * L.eval q := by
  simp only [eval, inner_add_right, inner_smul_right]
  linear_combination L.offset * hab.symm

theorem norm_normal_pos (L : Hyperplane d) : 0 < ‖L.normal‖ :=
  norm_pos_iff.mpr L.normal_ne_zero

theorem euclidDist_nonneg (L : Hyperplane d) (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ L.euclidDist p :=
  div_nonneg (abs_nonneg _) L.norm_normal_pos.le

theorem euclidDist_pos_of_pos (L : Hyperplane d) {p : EuclideanSpace ℝ (Fin d)}
    (hp : 0 < L.eval p) : 0 < L.euclidDist p :=
  div_pos (abs_pos.mpr hp.ne') L.norm_normal_pos

theorem euclidDist_eq_div_of_nonneg (L : Hyperplane d) {p : EuclideanSpace ℝ (Fin d)}
    (hp : 0 ≤ L.eval p) : L.euclidDist p = L.eval p / ‖L.normal‖ := by
  rw [euclidDist, abs_of_nonneg hp]

/-- The closed-form formula `|f_L(p)| / ‖w‖` equals the minimum Euclidean distance `infDist p L`. -/
theorem euclidDist_eq_infDist (L : Hyperplane d) (p : EuclideanSpace ℝ (Fin d)) :
    L.euclidDist p = Metric.infDist p L.zeroSet := by
  have hw : ‖L.normal‖ ≠ 0 := L.norm_normal_pos.ne'
  have hw2 : ‖L.normal‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw
  set x₀ : EuclideanSpace ℝ (Fin d) := p - (L.eval p / ‖L.normal‖ ^ 2) • L.normal
  have hx₀ : x₀ ∈ L.zeroSet := by
    change L.eval x₀ = 0
    simp only [x₀, eval, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : (⟪L.normal, p⟫ + L.offset) / ‖L.normal‖ ^ 2 * ‖L.normal‖ ^ 2 =
        ⟪L.normal, p⟫ + L.offset :=
      div_mul_cancel₀ _ hw2
    linarith
  have hdist_x₀ : dist p x₀ = L.euclidDist p := by
    rw [dist_eq_norm]
    have hsub : p - x₀ = (L.eval p / ‖L.normal‖ ^ 2) • L.normal := by simp [x₀]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖L.normal‖),
      euclidDist]
    field_simp [hw]
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist ⟨x₀, hx₀⟩]
    intro y hy
    have hy0 : L.eval y = 0 := hy
    have hdiff : L.eval p = ⟪L.normal, p - y⟫ := by
      simp only [eval, inner_sub_right] at hy0 ⊢
      linarith
    have hcs : |L.eval p| ≤ ‖L.normal‖ * ‖p - y‖ := by
      rw [hdiff]
      exact abs_real_inner_le_norm L.normal (p - y)
    rw [euclidDist, div_le_iff₀ L.norm_normal_pos, dist_eq_norm, mul_comm]
    exact hcs
  · exact hdist_x₀ ▸ Metric.infDist_le_dist_of_mem hx₀

theorem isOpen_posHalfSpace (L : Hyperplane d) : IsOpen L.posHalfSpace :=
  isOpen_lt continuous_const L.continuous_eval

theorem isClosed_closedPosHalfSpace (L : Hyperplane d) : IsClosed L.closedPosHalfSpace :=
  isClosed_le continuous_const L.continuous_eval

theorem isOpen_negHalfSpace (L : Hyperplane d) : IsOpen L.negHalfSpace :=
  isOpen_lt L.continuous_eval continuous_const

theorem isClosed_zeroSet (L : Hyperplane d) : IsClosed L.zeroSet :=
  isClosed_eq L.continuous_eval continuous_const

end Hyperplane

/-- A bounded, full-dimensional convex polytope `Ω = cl (⋂ i, L_i⁺)` in `ℝ^d` defined by a
finite family `ℒ = {L_i}_{i=1}^m` of hyperplanes (Section 2 of `arXiv:2601.13410`). -/
structure PolytopeDomain (d m : ℕ) where
  /-- The `m` bounding hyperplanes `L_1, ..., L_m`. -/
  planes : Fin m → Hyperplane d
  /-- Full-dimensionality: the open intersection `⋂ i, L_i⁺` is nonempty. -/
  openInter_nonempty : (⋂ i : Fin m, (planes i).posHalfSpace).Nonempty
  /-- Boundedness of the closure `Ω = cl (⋂ i, L_i⁺)`. -/
  isBounded : Bornology.IsBounded (closure (⋂ i : Fin m, (planes i).posHalfSpace))

namespace PolytopeDomain

variable {d m : ℕ}

/-- The open intersection `⋂ i, L_i⁺` of the open positive half-spaces. -/
def openInter (Ω : PolytopeDomain d m) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i : Fin m, (Ω.planes i).posHalfSpace

/-- The polytope domain `Ω = cl (⋂ i, L_i⁺)`. -/
def carrier (Ω : PolytopeDomain d m) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure Ω.openInter

/-- The closed half-space intersection `{x | ∀ i, f_{L_i}(x) ≥ 0}`. -/
def closedInter (Ω : PolytopeDomain d m) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i : Fin m, (Ω.planes i).closedPosHalfSpace

theorem mem_openInter_iff (Ω : PolytopeDomain d m) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Ω.openInter ↔ ∀ i : Fin m, 0 < (Ω.planes i).eval x := by
  simp [openInter, Hyperplane.posHalfSpace]

theorem mem_closedInter_iff (Ω : PolytopeDomain d m) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Ω.closedInter ↔ ∀ i : Fin m, 0 ≤ (Ω.planes i).eval x := by
  simp [closedInter, Hyperplane.closedPosHalfSpace]

theorem isOpen_openInter (Ω : PolytopeDomain d m) : IsOpen Ω.openInter :=
  isOpen_iInter_of_finite fun i => (Ω.planes i).isOpen_posHalfSpace

theorem isClosed_closedInter (Ω : PolytopeDomain d m) : IsClosed Ω.closedInter :=
  isClosed_iInter fun i => (Ω.planes i).isClosed_closedPosHalfSpace

/-- Because `⋂ i, L_i⁺` is nonempty, its closure `Ω` equals the closed half-space intersection
`{x | ∀ i, f_{L_i}(x) ≥ 0}`. -/
theorem carrier_eq_closedInter (Ω : PolytopeDomain d m) : Ω.carrier = Ω.closedInter := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun x hx => ?_) Ω.isClosed_closedInter
    rw [mem_closedInter_iff]
    rw [mem_openInter_iff] at hx
    exact fun i => (hx i).le
  · intro x hx
    rw [mem_closedInter_iff] at hx
    obtain ⟨p₀, hp₀⟩ := Ω.openInter_nonempty
    change p₀ ∈ Ω.openInter at hp₀
    rw [mem_openInter_iff] at hp₀
    rw [carrier, Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / (2 * (‖p₀ - x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨(1 - t) • x + t • p₀, ?_, ?_⟩
    · rw [mem_openInter_iff]
      intro i
      rw [(Ω.planes i).eval_convexCombo x p₀ (1 - t) t (by ring)]
      have h1 : 0 ≤ (1 - t) * (Ω.planes i).eval x := mul_nonneg (by linarith) (hx i)
      have h2 : 0 < t * (Ω.planes i).eval p₀ := mul_pos ht_pos (hp₀ i)
      linarith
    · rw [dist_eq_norm]
      have hdiff : x - ((1 - t) • x + t • p₀) = (-t) • (p₀ - x) := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have ht_le : t ≤ ε / (2 * (‖p₀ - x‖ + 1)) := min_le_right _ _
      have h1 : t * ‖p₀ - x‖ ≤ ε / (2 * (‖p₀ - x‖ + 1)) * ‖p₀ - x‖ :=
        mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      have h2 : ε / (2 * (‖p₀ - x‖ + 1)) * ‖p₀ - x‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (p₀ - x)]
      linarith

theorem mem_carrier_iff (Ω : PolytopeDomain d m) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Ω.carrier ↔ ∀ i : Fin m, 0 ≤ (Ω.planes i).eval x := by
  rw [carrier_eq_closedInter, mem_closedInter_iff]

/-- The topological interior of `Ω` equals the open intersection `⋂ i, L_i⁺`. -/
theorem interior_carrier_eq_openInter (Ω : PolytopeDomain d m) :
    interior Ω.carrier = Ω.openInter := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure Ω.isOpen_openInter)
  intro x hx
  rw [mem_openInter_iff]
  intro i
  have hx_ge : 0 ≤ (Ω.planes i).eval x := (Ω.mem_carrier_iff.mp (interior_subset hx)) i
  rcases hx_ge.lt_or_eq with hpos | heq
  · exact hpos
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    set w := (Ω.planes i).normal
    have hw : 0 < ‖w‖ := (Ω.planes i).norm_normal_pos
    set y : EuclideanSpace ℝ (Fin d) := x - (ε / (2 * ‖w‖)) • w
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = (-(ε / (2 * ‖w‖))) • w := by simp [y]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hε (by positivity))]
      have hcalc : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp [hw.ne']
      linarith
    have hy_ge : 0 ≤ (Ω.planes i).eval y := (Ω.mem_carrier_iff.mp (hball hy_ball)) i
    have hy_val : (Ω.planes i).eval y = -(ε / 2) * ‖w‖ := by
      have h1 : y = x + (-(ε / (2 * ‖w‖))) • w := by simp [y, sub_eq_add_neg]
      rw [h1, (Ω.planes i).eval_add_smul, ← heq, zero_add]
      have hinner : ⟪(Ω.planes i).normal, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [hinner]
      field_simp [hw.ne']
    linarith [mul_pos (half_pos hε) hw]

theorem mem_interior_carrier_iff (Ω : PolytopeDomain d m) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior Ω.carrier ↔ ∀ i : Fin m, 0 < (Ω.planes i).eval x := by
  rw [interior_carrier_eq_openInter, mem_openInter_iff]

theorem convex_carrier (Ω : PolytopeDomain d m) : Convex ℝ Ω.carrier := by
  intro x hx y hy a b ha hb hab
  rw [mem_carrier_iff] at hx hy ⊢
  intro i
  rw [(Ω.planes i).eval_convexCombo x y a b hab]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem convex_interior_carrier (Ω : PolytopeDomain d m) : Convex ℝ (interior Ω.carrier) :=
  Ω.convex_carrier.interior

theorem isBounded_carrier (Ω : PolytopeDomain d m) : Bornology.IsBounded Ω.carrier :=
  Ω.isBounded

theorem isCompact_carrier (Ω : PolytopeDomain d m) : IsCompact Ω.carrier :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.isBounded

/-- Along any nonzero direction `v`, boundedness of `Ω` guarantees some hyperplane `L_i` has
`⟪w_i, v⟫ < 0`, so every ray from `p ∈ int(Ω)` eventually exits `Ω`. -/
theorem exists_inner_neg (Ω : PolytopeDomain d m) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∃ i : Fin m, ⟪(Ω.planes i).normal, v⟫ < 0 := by
  by_contra! hge
  obtain ⟨p₀, hp₀⟩ := Ω.openInter_nonempty
  change p₀ ∈ Ω.openInter at hp₀
  rw [mem_openInter_iff] at hp₀
  obtain ⟨R, hR⟩ := Ω.isBounded.subset_closedBall p₀
  have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (|R| + 1) / ‖v‖
  have ht : 0 < t := div_pos (by positivity) hnorm_v
  have hmem : p₀ + t • v ∈ Ω.carrier := by
    rw [mem_carrier_iff]
    intro i
    rw [(Ω.planes i).eval_add_smul]
    exact add_nonneg (hp₀ i).le (mul_nonneg ht.le (hge i))
  have hdist : dist (p₀ + t • v) p₀ ≤ R := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    div_mul_cancel₀ _ hnorm_v.ne'] at hdist
  linarith [le_abs_self R]

/-- Any bounded full-dimensional polytope in `ℝ^d` with `d ≥ 1` has at least two bounding
hyperplanes. -/
theorem two_le_planes (Ω : PolytopeDomain d m) (hd : 0 < d) : 2 ≤ m := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, hd⟩) h
    simp [e] at h0
  obtain ⟨i, hi⟩ := Ω.exists_inner_neg he
  obtain ⟨j, hj⟩ := Ω.exists_inner_neg (neg_ne_zero.mpr he)
  rw [inner_neg_right, neg_lt_zero] at hj
  have hij : i ≠ j := fun h => by subst h; linarith
  have hcard : 2 ≤ Fintype.card (Fin m) :=
    Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  simpa using hcard

/-- If `m ≥ 1`, no point `q ∈ ℝ^d` can simultaneously satisfy `f_{L_i}(q) ≤ 0` for all `i`. -/
theorem exists_eval_pos (Ω : PolytopeDomain d m) (hm : 0 < m) (q : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin m, 0 < (Ω.planes i).eval q := by
  by_contra! hle
  obtain ⟨p₀, hp₀⟩ := Ω.openInter_nonempty
  change p₀ ∈ Ω.openInter at hp₀
  rw [mem_openInter_iff] at hp₀
  by_cases hpq : p₀ = q
  · subst hpq
    exact absurd (hle ⟨0, hm⟩) (not_le.mpr (hp₀ ⟨0, hm⟩))
  · obtain ⟨i, hi⟩ := Ω.exists_inner_neg (sub_ne_zero.mpr hpq)
    have hdiff : (Ω.planes i).eval p₀ - (Ω.planes i).eval q =
        ⟪(Ω.planes i).normal, p₀ - q⟫ := by
      simp [Hyperplane.eval, inner_sub_right]
    linarith [hp₀ i, hle i]

/-- For distinct `p, q ∈ int(Ω)`, there exists a bounding hyperplane `L_i` with
`f_{L_i}(q) < f_{L_i}(p)`. -/
theorem exists_eval_lt (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)}
    (hpq : p ≠ q) : ∃ i : Fin m, (Ω.planes i).eval q < (Ω.planes i).eval p := by
  obtain ⟨i, hi⟩ := Ω.exists_inner_neg (sub_ne_zero.mpr hpq.symm)
  refine ⟨i, ?_⟩
  have hdiff : (Ω.planes i).eval q - (Ω.planes i).eval p =
      ⟪(Ω.planes i).normal, q - p⟫ := by
    simp [Hyperplane.eval, inner_sub_right]
  linarith

/-! ### Ray exit endpoints and geometric Funk / Hilbert distances -/

/-- The exit parameter `t_+ = sup {t ≥ 0 | p + t • (q - p) ∈ Ω}` along the ray from `p` through
`q`. For distinct `p, q ∈ int(Ω)`, `1 < t_+` and `p + t_+ • (q - p) ∈ ∂Ω`. -/
noncomputable def rayExitParam (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ p + t • (q - p) ∈ Ω.carrier}

/-- The boundary intersection point `q' = p + t_+ • (q - p)` of the ray `p → q` with `∂Ω`. -/
noncomputable def rayExitPoint (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  p + Ω.rayExitParam p q • (q - p)

theorem rayExitPoint_eq (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    Ω.rayExitPoint p q = p + Ω.rayExitParam p q • (q - p) := by rfl

/-- The geometric forward Funk distance `d_Ω^F(p, q)` (Eq. (1) of `arXiv:2601.13410`):
`0` if `p = q`, and `ln (‖p - q'‖ / ‖q - q'‖)` where `q'` is the boundary point of `Ω` along
the ray from `p` through `q`. -/
noncomputable def funkDist (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  have := Classical.decEq (EuclideanSpace ℝ (Fin d))
  if p = q then 0
  else Real.log (‖p - Ω.rayExitPoint p q‖ / ‖q - Ω.rayExitPoint p q‖)

theorem funkDist_of_ne (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)} (hpq : p ≠ q) :
    Ω.funkDist p q = Real.log (‖p - Ω.rayExitPoint p q‖ / ‖q - Ω.rayExitPoint p q‖) := by
  simp [funkDist, hpq]

/-- The geometric reverse Funk distance `d_Ω^{rF}(p, q) := d_Ω^F(q, p)` (Eq. (2) of
`arXiv:2601.13410`). -/
noncomputable def revFunkDist (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Ω.funkDist q p

theorem revFunkDist_eq (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    Ω.revFunkDist p q = Ω.funkDist q p := by rfl

/-- The geometric Hilbert distance `d_Ω^H(p, q) := (d_Ω^F(p, q) + d_Ω^{rF}(p, q)) / 2` (Eq. (3)
of `arXiv:2601.13410`). -/
noncomputable def hilbertDist (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Ω.funkDist p q + Ω.revFunkDist p q) / 2

theorem hilbertDist_eq (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    Ω.hilbertDist p q = (Ω.funkDist p q + Ω.revFunkDist p q) / 2 := by rfl

/-- The closed forward Funk ball `B_Ω^F(p, r) = {q ∈ int(Ω) | d_Ω^F(p, q) ≤ r}` (Section 2.2 of
`arXiv:2601.13410`). -/
def funkBall (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q ∈ interior Ω.carrier | Ω.funkDist p q ≤ r}

theorem mem_funkBall_iff_dist (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    q ∈ Ω.funkBall p r ↔ q ∈ interior Ω.carrier ∧ Ω.funkDist p q ≤ r := by rfl

/-- The closed reverse Funk ball `B_Ω^{rF}(p, r) = {q ∈ int(Ω) | d_Ω^{rF}(p, q) ≤ r}`. -/
def revFunkBall (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q ∈ interior Ω.carrier | Ω.revFunkDist p q ≤ r}

theorem mem_revFunkBall_iff_dist (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} :
    q ∈ Ω.revFunkBall p r ↔ q ∈ interior Ω.carrier ∧ Ω.revFunkDist p q ≤ r := by rfl

/-- The closed Hilbert ball `B_Ω^H(p, r) = {q ∈ int(Ω) | d_Ω^H(p, q) ≤ r}` (Section 2.2 of
`arXiv:2601.13410`). -/
def hilbertBall (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q ∈ interior Ω.carrier | Ω.hilbertDist p q ≤ r}

theorem mem_hilbertBall_iff_dist (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} :
    q ∈ Ω.hilbertBall p r ↔ q ∈ interior Ω.carrier ∧ Ω.hilbertDist p q ≤ r := by rfl

@[simp]
theorem funkDist_self (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) :
    Ω.funkDist p p = 0 := by
  simp [funkDist]

@[simp]
theorem revFunkDist_self (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) :
    Ω.revFunkDist p p = 0 := by
  simp [revFunkDist]

@[simp]
theorem hilbertDist_self (Ω : PolytopeDomain d m) (p : EuclideanSpace ℝ (Fin d)) :
    Ω.hilbertDist p p = 0 := by
  simp [hilbertDist]

theorem hilbertDist_comm (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    Ω.hilbertDist p q = Ω.hilbertDist q p := by
  simp only [hilbertDist, revFunkDist, add_comm]

/-- For distinct `p, q ∈ int(Ω)`, the ray exit parameter `t_+` is attained and equals the minimum
of `f_{L_i}(p) / (f_{L_i}(p) - f_{L_i}(q))` over all `i` with `f_{L_i}(q) < f_{L_i}(p)`. -/
theorem rayExitParam_spec (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior Ω.carrier) (hq : q ∈ interior Ω.carrier) (hpq : p ≠ q) :
    1 < Ω.rayExitParam p q ∧
      Ω.rayExitPoint p q ∈ Ω.carrier ∧
      (∀ i : Fin m, (Ω.planes i).eval q < (Ω.planes i).eval p →
        Ω.rayExitParam p q ≤
          (Ω.planes i).eval p / ((Ω.planes i).eval p - (Ω.planes i).eval q)) ∧
      ∃ i : Fin m, (Ω.planes i).eval q < (Ω.planes i).eval p ∧
        Ω.rayExitParam p q =
          (Ω.planes i).eval p / ((Ω.planes i).eval p - (Ω.planes i).eval q) := by
  classical
  rw [mem_interior_carrier_iff] at hp hq
  set S : Finset (Fin m) := Finset.univ.filter fun i => (Ω.planes i).eval q < (Ω.planes i).eval p
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Ω.exists_eval_lt hpq
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let g : Fin m → ℝ := fun i => (Ω.planes i).eval p / ((Ω.planes i).eval p - (Ω.planes i).eval q)
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image g hSne
  have hi₀ : (Ω.planes i₀).eval q < (Ω.planes i₀).eval p := (Finset.mem_filter.mp hi₀S).2
  have hgi₀_gt_one : 1 < g i₀ := by
    rw [one_lt_div (sub_pos.mpr hi₀)]
    linarith [hq i₀]
  have hmem_t : ∀ t : ℝ, 0 ≤ t → (p + t • (q - p) ∈ Ω.carrier ↔ t ≤ g i₀) := by
    intro t ht
    rw [mem_carrier_iff]
    constructor
    · intro h
      have hi₀_ge := h i₀
      rw [(Ω.planes i₀).eval_line] at hi₀_ge
      rw [le_div_iff₀ (sub_pos.mpr hi₀)]
      linarith
    · intro hle i
      rw [(Ω.planes i).eval_line]
      by_cases hlt : (Ω.planes i).eval q < (Ω.planes i).eval p
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hti : t ≤ g i := hle.trans (hi₀min i hiS)
        have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hti
        linarith
      · push Not at hlt
        nlinarith [hp i]
  have hset_eq : {t : ℝ | 0 ≤ t ∧ p + t • (q - p) ∈ Ω.carrier} = Set.Icc 0 (g i₀) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨ht, hmem⟩ => ⟨ht, (hmem_t t ht).mp hmem⟩,
      fun ⟨ht, hle⟩ => ⟨ht, (hmem_t t ht).mpr hle⟩⟩
  have hparam : Ω.rayExitParam p q = g i₀ := by
    rw [rayExitParam, hset_eq, csSup_Icc (by linarith)]
  refine ⟨hparam ▸ hgi₀_gt_one, ?_, ?_, i₀, hi₀, hparam⟩
  · rw [rayExitPoint, hparam]
    exact (hmem_t (g i₀) (by linarith)).mpr le_rfl
  · intro i hi
    rw [hparam]
    exact hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The ray exit parameter equals the `sSup` of ray parameters inside `Ω`. -/
theorem rayExitParam_eq_sSup (Ω : PolytopeDomain d m) (p q : EuclideanSpace ℝ (Fin d)) :
    Ω.rayExitParam p q = sSup {t : ℝ | 0 ≤ t ∧ p + t • (q - p) ∈ Ω.carrier} := by rfl

/-- The open intersection equals `⋂ i, (Ω.planes i).posHalfSpace`. -/
theorem openInter_eq (Ω : PolytopeDomain d m) :
    Ω.openInter = ⋂ i : Fin m, (Ω.planes i).posHalfSpace := by rfl

/-- For distinct `p, q ∈ int(Ω)`, `rayExitPoint p q` lies on the topological boundary `∂Ω`. -/
theorem rayExitPoint_mem_frontier (Ω : PolytopeDomain d m) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior Ω.carrier) (hq : q ∈ interior Ω.carrier) (hpq : p ≠ q) :
    Ω.rayExitPoint p q ∈ frontier Ω.carrier := by
  obtain ⟨_, hmem, _, i₀, hi₀, heq⟩ := Ω.rayExitParam_spec hp hq hpq
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  have hpos : 0 < (Ω.planes i₀).eval (Ω.rayExitPoint p q) :=
    (Ω.mem_interior_carrier_iff.mp hint) i₀
  rw [rayExitPoint, (Ω.planes i₀).eval_line, heq] at hpos
  have hsub : (Ω.planes i₀).eval p - (Ω.planes i₀).eval q ≠ 0 := (sub_pos.mpr hi₀).ne'
  have hzero : (Ω.planes i₀).eval p +
      (Ω.planes i₀).eval p / ((Ω.planes i₀).eval p - (Ω.planes i₀).eval q) *
        ((Ω.planes i₀).eval q - (Ω.planes i₀).eval p) = 0 := by
    field_simp [hsub]
    ring
  linarith

end PolytopeDomain

end Papers.arxiv_2601_13410
