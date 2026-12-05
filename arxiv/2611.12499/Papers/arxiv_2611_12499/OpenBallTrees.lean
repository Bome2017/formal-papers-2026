module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.Bisimulation
public import Papers.arxiv_2611_12499.DynamicKripke

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Open Ball Trees in $\mathbb{R}^2$ and the Map $\dot\omega$

Formalization of open ball trees and $\dot\omega$ from Section 3 of David Fern\'andez-Duque,
*Dynamic Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex`
lines 146–305):

- **Open balls and circle intersection**: `Plane`, `OpenBall`, boundary/closure lemmas,
  injectivity of `OpenBall.toSet`, and the circle-intersection lemma for overlapping,
  incomparable open balls.
- **Open ball trees (`obt1`–`obt3`) and $\dot\omega$**: `OpenBallTree`, nesting
  (`nested_or_disjoint`), ancestor chains (`dom`, `lim`, `minBall`, `chainSeq`),
  `IsBallTreeCont`, `dotOmega`, and continuity of `dotOmega` into the Alexandrov topology
  (`dotOmega_continuous`).
- **Tree interior**: `treeInterior`, openness of fibers (`isOpen_treeInterior_fiber`), and
  constancy of `dotOmega` on connected subsets of `treeInterior` (`dotOmega_const_on_connected`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

/-! ### Open balls in $\mathbb{R}^2$ and the circle intersection lemma -/

section OpenBalls

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

lemma mkPlane_def (x y : ℝ) : mkPlane x y = WithLp.toLp 2 ![x, y] := rfl
@[simp] lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

lemma plane_eq_mkPlane (p : Plane) : p = mkPlane (p 0) (p 1) := by
  ext i; fin_cases i <;> rfl

lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; rfl

lemma norm_mkPlane_one_zero : ‖mkPlane 1 0‖ = 1 := by
  have hsq : ‖mkPlane 1 0‖ ^ 2 = 1 := by simp [norm_sq_plane]
  nlinarith [norm_nonneg (mkPlane 1 0)]

/-- Rotate a vector in `Plane` counterclockwise by $\pi / 2$. -/
def rot90 (p : Plane) : Plane := mkPlane (-p 1) (p 0)

@[simp] lemma rot90_zero (p : Plane) : rot90 p 0 = -p 1 := rfl
@[simp] lemma rot90_one (p : Plane) : rot90 p 1 = p 0 := rfl

lemma norm_cos_sin_combo (u : Plane) (hu : ‖u‖ = 1) (θ : ℝ) :
    ‖Real.cos θ • u + Real.sin θ • rot90 u‖ = 1 := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu, one_pow] at this; exact this.symm
  have hsq : ‖Real.cos θ • u + Real.sin θ • rot90 u‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    have h0 : (Real.cos θ • u + Real.sin θ • rot90 u) 0 =
        Real.cos θ * u 0 - Real.sin θ * u 1 := by simp [rot90, sub_eq_add_neg]
    have h1' : (Real.cos θ • u + Real.sin θ • rot90 u) 1 =
        Real.cos θ * u 1 + Real.sin θ * u 0 := by simp [rot90]
    rw [h0, h1']
    calc (Real.cos θ * u 0 - Real.sin θ * u 1) ^ 2 +
          (Real.cos θ * u 1 + Real.sin θ * u 0) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, h1, mul_one]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • rot90 u)]

/-- An open ball in $\mathbb{R}^2$ specified by center and positive radius. -/
@[ext] structure OpenBall where
  /-- Center of the open ball. -/
  center : Plane
  /-- Radius of the open ball. -/
  radius : ℝ
  /-- Positivity of the radius. -/
  radius_pos : 0 < radius

namespace OpenBall

/-- The open subset of $\mathbb{R}^2$ represented by `B`. -/
noncomputable def toSet (B : OpenBall) : Set Plane := Metric.ball B.center B.radius

lemma toSet_def (B : OpenBall) : B.toSet = Metric.ball B.center B.radius := rfl

@[simp, grind =] lemma mem_toSet {B : OpenBall} {x : Plane} :
    x ∈ B.toSet ↔ dist x B.center < B.radius := Iff.rfl

lemma center_mem_toSet (B : OpenBall) : B.center ∈ B.toSet := by simp [B.radius_pos]
lemma isOpen_toSet (B : OpenBall) : IsOpen B.toSet := Metric.isOpen_ball
lemma nonempty_toSet (B : OpenBall) : B.toSet.Nonempty := ⟨B.center, B.center_mem_toSet⟩
lemma frontier_toSet (B : OpenBall) : frontier B.toSet = Metric.sphere B.center B.radius :=
  frontier_ball B.center B.radius_pos.ne'
lemma closure_toSet (B : OpenBall) : closure B.toSet = Metric.closedBall B.center B.radius :=
  closure_ball B.center B.radius_pos.ne'

lemma nonempty_frontier (B : OpenBall) : (frontier B.toSet).Nonempty := by
  rw [B.frontier_toSet]
  refine ⟨B.center + B.radius • mkPlane 1 0, ?_⟩
  simp [norm_smul, abs_of_pos B.radius_pos, norm_mkPlane_one_zero]

/-- Diameter $2 r$ of an `OpenBall`. -/
def diam (B : OpenBall) : ℝ := 2 * B.radius

lemma diam_def (B : OpenBall) : B.diam = 2 * B.radius := rfl
lemma diam_pos (B : OpenBall) : 0 < B.diam := by rw [diam_def]; linarith [B.radius_pos]

lemma dist_lt_diam {B : OpenBall} {x y : Plane} (hx : x ∈ B.toSet) (hy : y ∈ B.toSet) :
    dist x y < B.diam := by
  rw [mem_toSet] at hx hy; rw [diam_def]
  calc dist x y ≤ dist x B.center + dist B.center y := dist_triangle _ _ _
    _ = dist x B.center + dist y B.center := by rw [dist_comm B.center y]
    _ < B.radius + B.radius := add_lt_add hx hy
    _ = 2 * B.radius := (two_mul _).symm

private lemma dist_add_unit_ray (c₁ c₂ : Plane) (t : ℝ) (ht : 0 ≤ t) :
    let u := if c₁ = c₂ then mkPlane 1 0 else (1 / dist c₁ c₂) • (c₁ - c₂)
    ‖u‖ = 1 ∧ dist (c₁ + t • u) c₂ = dist c₁ c₂ + t := by
  intro u
  by_cases hc : c₁ = c₂
  · simp only [u, hc, ↓reduceIte, dist_self, zero_add, dist_eq_norm, add_sub_cancel_left,
      norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg ht, and_self]
  · have hd : 0 < dist c₁ c₂ := dist_pos.mpr hc
    have hu : ‖u‖ = 1 := by
      simp only [u, hc, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
        ← dist_eq_norm c₁ c₂, one_div_mul_cancel hd.ne']
    refine ⟨hu, ?_⟩
    have hvec : c₁ + t • u - c₂ = (1 + t / dist c₁ c₂) • (c₁ - c₂) := by
      simp only [u, hc, ↓reduceIte, smul_smul, add_sub_right_comm, add_smul, one_smul]; ring_nf
    have hpos : 0 < 1 + t / dist c₁ c₂ :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht hd.le)
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      ← dist_eq_norm c₁ c₂]
    field_simp

lemma radius_le_of_subset {B₁ B₂ : OpenBall} (h : B₁.toSet ⊆ B₂.toSet) :
    B₁.radius ≤ B₂.radius := by
  by_contra hlt; push Not at hlt
  let δ := min (B₁.radius / 2) ((B₁.radius - B₂.radius) / 2)
  have hδ0 : 0 < δ := lt_min (div_pos B₁.radius_pos zero_lt_two) (by linarith)
  have hδ1 : δ < B₁.radius := lt_of_le_of_lt (min_le_left _ _) (by linarith [B₁.radius_pos])
  have hδ2 : B₂.radius < B₁.radius - δ := by
    linarith [min_le_right (B₁.radius / 2) ((B₁.radius - B₂.radius) / 2)]
  obtain ⟨hu, hdist⟩ :=
    dist_add_unit_ray B₁.center B₂.center (B₁.radius - δ) (by linarith)
  set u := if B₁.center = B₂.center then mkPlane 1 0
    else (1 / dist B₁.center B₂.center) • (B₁.center - B₂.center)
  have hx1 : B₁.center + (B₁.radius - δ) • u ∈ B₁.toSet := by
    rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hx2 : dist (B₁.center + (B₁.radius - δ) • u) B₂.center < B₂.radius := h hx1
  linarith [dist_nonneg (x := B₁.center) (y := B₂.center)]

theorem toSet_inj : Function.Injective OpenBall.toSet := by
  intro B₁ B₂ hEq
  have hr : B₁.radius = B₂.radius :=
    le_antisymm (radius_le_of_subset hEq.le) (radius_le_of_subset hEq.ge)
  have hc : B₁.center = B₂.center := by
    by_contra hne
    let d := dist B₁.center B₂.center
    have hd : 0 < d := dist_pos.mpr hne
    let t := max (B₁.radius / 2) (B₁.radius - d / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (div_pos B₁.radius_pos zero_lt_two) (le_max_left _ _)
    have ht1 : t < B₁.radius := max_lt (by linarith [B₁.radius_pos]) (by linarith)
    obtain ⟨hu, hdist⟩ := dist_add_unit_ray B₁.center B₂.center t ht0.le
    set u := if B₁.center = B₂.center then mkPlane 1 0
      else (1 / d) • (B₁.center - B₂.center)
    have hx1 : B₁.center + t • u ∈ B₁.toSet := by
      rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_pos ht0]
      exact ht1
    have hx2 : dist (B₁.center + t • u) B₂.center < B₂.radius :=
      OpenBall.mem_toSet.mp (hEq ▸ hx1)
    have htd : B₁.radius - d / 2 ≤ t := le_max_right _ _
    linarith
  exact OpenBall.ext hc hr

/-- **Circle intersection lemma**: two overlapping open balls in $\mathbb{R}^2$, neither
contained in the other, have intersecting frontiers (circles). -/
theorem circle_intersection {B₁ B₂ : OpenBall} (hinter : (B₁.toSet ∩ B₂.toSet).Nonempty)
    (hn12 : ¬ B₁.toSet ⊆ B₂.toSet) (hn21 : ¬ B₂.toSet ⊆ B₁.toSet) :
    (frontier B₁.toSet ∩ frontier B₂.toSet).Nonempty := by
  have hcne : B₁.center ≠ B₂.center := by
    intro hEq; rcases le_total B₁.radius B₂.radius with hle | hle
    · exact hn12 (fun x hx ↦ by rw [mem_toSet, ← hEq]; exact lt_of_lt_of_le hx hle)
    · exact hn21 (fun x hx ↦ by rw [mem_toSet, hEq]; exact lt_of_lt_of_le hx hle)
  let d : ℝ := dist B₁.center B₂.center
  have hd : 0 < d := dist_pos.mpr hcne
  obtain ⟨y, hy1, hy2⟩ := hinter
  have hd_lt : d < B₁.radius + B₂.radius :=
    lt_of_le_of_lt (dist_triangle B₁.center y B₂.center)
      (by rw [dist_comm B₁.center y]; exact add_lt_add hy1 hy2)
  obtain ⟨z, hz1, hz2⟩ := Set.not_subset.mp hn12
  rw [mem_toSet] at hz1 hz2; push Not at hz2
  have hz_ineq : B₂.radius < B₁.radius + d := by
    linarith [dist_triangle z B₁.center B₂.center]
  obtain ⟨w, hw2, hw1⟩ := Set.not_subset.mp hn21
  rw [mem_toSet] at hw2 hw1; push Not at hw1
  have hw_ineq : B₁.radius < B₂.radius + d := by
    have := dist_triangle w B₂.center B₁.center
    rw [dist_comm B₂.center B₁.center] at this; linarith
  let u : Plane := (1 / d) • (B₂.center - B₁.center)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
      ← dist_eq_norm B₂.center B₁.center, dist_comm, one_div_mul_cancel hd.ne']
  let p : ℝ → Plane :=
    fun θ ↦ B₁.center + B₁.radius • (Real.cos θ • u + Real.sin θ • rot90 u)
  have hp_cont : Continuous p := continuous_const.add
    (((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).const_smul B₁.radius)
  have hp_sphere : ∀ θ : ℝ, p θ ∈ frontier B₁.toSet := fun θ ↦ by
    rw [B₁.frontier_toSet, Metric.mem_sphere, dist_eq_norm,
      show p θ - B₁.center = B₁.radius • (Real.cos θ • u + Real.sin θ • rot90 u)
        by simp [p],
      norm_smul, norm_cos_sin_combo u hu θ, mul_one, Real.norm_eq_abs, abs_of_pos B₁.radius_pos]
  let f : ℝ → ℝ := fun θ ↦ dist (p θ) B₂.center
  have hsub : B₁.center - B₂.center = (-d) • u := by
    simp only [u, smul_smul]; have : -d * (1 / d) = -1 := by field_simp
    rw [this, neg_one_smul, neg_sub]
  have hf0 : f 0 < B₂.radius := by
    have hp0 : p 0 - B₂.center = (B₁.radius - d) • u := by
      simp only [p, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
      rw [add_sub_right_comm, hsub, sub_smul, neg_smul]; abel
    rw [show f 0 = dist (p 0) B₂.center from rfl, dist_eq_norm, hp0, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hfpi : B₂.radius < f Real.pi := by
    have hppi : p Real.pi - B₂.center = (-(B₁.radius + d)) • u := by
      simp only [p, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
      rw [add_sub_right_comm, hsub]; module
    rw [show f Real.pi = dist (p Real.pi) B₂.center from rfl, dist_eq_norm, hppi, norm_smul, hu,
      mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [B₁.radius_pos])]
    exact hz_ineq
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc Real.pi_pos.le
    (hp_cont.dist continuous_const).continuousOn ⟨hf0.le, hfpi.le⟩
  exact ⟨p θ, hp_sphere θ, B₂.frontier_toSet ▸ Metric.mem_sphere.mpr hθ⟩

end OpenBall
end OpenBalls

/-! ### Open ball trees (`obt1`–`obt3`), chains, and continuity of $\dot\omega$ -/

section OpenBallTrees

/-- An open ball tree in $\mathbb{R}^2$ (`DTLR2.tex` Section 3, properties `(obt1)`–`(obt3)`). -/
structure OpenBallTree where
  /-- The collection of open balls in the tree. -/
  balls : Set OpenBall
  /-- The maximum ball under inclusion (`root(Θ)`). -/
  root : OpenBall
  /-- Property `(obt1)` part 1: `root ∈ Θ`. -/
  root_mem : root ∈ balls
  /-- Property `(obt1)` part 2: every ball in `Θ` is contained in `root`. -/
  subset_root : ∀ B ∈ balls, B.toSet ⊆ root.toSet
  /-- Property `(obt2)`: distinct balls have disjoint boundaries. -/
  disjoint_frontier : ∀ B₁ ∈ balls, ∀ B₂ ∈ balls,
    (frontier B₁.toSet ∩ frontier B₂.toSet).Nonempty → B₁ = B₂
  /-- Property `(obt3)`: for every `ε > 0`, only finitely many balls have diameter `≥ ε`. -/
  finite_diam_ge : ∀ ε > 0, {B ∈ balls | ε ≤ B.diam}.Finite

namespace OpenBallTree

lemma toSet_injOn (Θ : OpenBallTree) : Set.InjOn OpenBall.toSet Θ.balls :=
  fun _ _ _ _ h ↦ OpenBall.toSet_inj h

/-- Any two intersecting balls of an `OpenBallTree` are nested. -/
theorem nested_or_disjoint (Θ : OpenBallTree) {B₁ B₂ : OpenBall}
    (h1 : B₁ ∈ Θ.balls) (h2 : B₂ ∈ Θ.balls)
    (hinter : (B₁.toSet ∩ B₂.toSet).Nonempty) :
    B₁.toSet ⊆ B₂.toSet ∨ B₂.toSet ⊆ B₁.toSet := by
  by_contra hnot; push Not at hnot
  have heq := Θ.disjoint_frontier B₁ h1 B₂ h2
    (OpenBall.circle_intersection hinter hnot.1 hnot.2)
  subst heq; exact hnot.1 Set.Subset.rfl

theorem closure_subset_of_ssubset (Θ : OpenBallTree) {B₁ B₂ : OpenBall}
    (h1 : B₁ ∈ Θ.balls) (h2 : B₂ ∈ Θ.balls) (hne : B₁ ≠ B₂)
    (hsub : B₁.toSet ⊆ B₂.toSet) :
    closure B₁.toSet ⊆ B₂.toSet := by
  intro x hx
  by_cases hmem : x ∈ B₂.toSet
  · exact hmem
  · exfalso
    have hfr2 : x ∈ frontier B₂.toSet :=
      ⟨closure_mono hsub hx, fun hi ↦ hmem (B₂.isOpen_toSet.interior_eq ▸ hi)⟩
    have hfr1 : x ∈ frontier B₁.toSet :=
      ⟨hx, fun hi ↦ hmem (hsub (B₁.isOpen_toSet.interior_eq ▸ hi))⟩
    exact hne (Θ.disjoint_frontier B₁ h1 B₂ h2 ⟨x, hfr1, hfr2⟩)

/-- The set of balls in `Θ` containing `x`. -/
def ancestors (Θ : OpenBallTree) (x : Plane) : Set OpenBall := {B ∈ Θ.balls | x ∈ B.toSet}

@[simp, grind =] lemma mem_ancestors {Θ : OpenBallTree} {x : Plane} {B : OpenBall} :
    B ∈ Θ.ancestors x ↔ B ∈ Θ.balls ∧ x ∈ B.toSet := Iff.rfl

lemma ancestors_total (Θ : OpenBallTree) {x : Plane} {B₁ B₂ : OpenBall}
    (h1 : B₁ ∈ Θ.ancestors x) (h2 : B₂ ∈ Θ.ancestors x) :
    B₁.toSet ⊆ B₂.toSet ∨ B₂.toSet ⊆ B₁.toSet :=
  Θ.nested_or_disjoint h1.1 h2.1 ⟨x, h1.2, h2.2⟩

theorem supersets_finite (Θ : OpenBallTree) {B₀ : OpenBall} :
    {B ∈ Θ.balls | B₀.toSet ⊆ B.toSet}.Finite := by
  refine (Θ.finite_diam_ge B₀.diam B₀.diam_pos).subset fun B ⟨hB, hsub⟩ ↦ ⟨hB, ?_⟩
  rw [OpenBall.diam_def, OpenBall.diam_def]
  exact mul_le_mul_of_nonneg_left (OpenBall.radius_le_of_subset hsub) (by norm_num)

theorem strictSupersets_finite (Θ : OpenBallTree) (B₀ : OpenBall) :
    {B ∈ Θ.balls | B₀.toSet ⊂ B.toSet}.Finite :=
  Θ.supersets_finite.subset (fun _ ⟨hB, hss⟩ ↦ ⟨hB, hss.1⟩)

/-- The depth of `B` in `Θ`: the number of balls in `Θ` strictly containing `B`. -/
noncomputable def depth (Θ : OpenBallTree) (B : OpenBall) : ℕ :=
  (Θ.strictSupersets_finite B).toFinset.card

lemma depth_root (Θ : OpenBallTree) : Θ.depth Θ.root = 0 := by
  rw [depth, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB; rw [Set.Finite.mem_toFinset] at hB
  exact hB.2.2 (Θ.subset_root B hB.1)

lemma depth_lt_of_ssubset (Θ : OpenBallTree) {B₁ B₂ : OpenBall}
    (h2 : B₂ ∈ Θ.balls) (hss : B₁.toSet ⊂ B₂.toSet) : Θ.depth B₂ < Θ.depth B₁ := by
  refine Finset.card_lt_card ⟨fun B hB ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset] at hB ⊢; exact ⟨hB.1, ssubset_trans hss hB.2⟩
  · have hmem : B₂ ∈ (Θ.strictSupersets_finite B₁).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨h2, hss⟩
    have := hsub hmem; rw [Set.Finite.mem_toFinset] at this
    exact this.2.2 Set.Subset.rfl

/-- `lim(Θ)`: points of `root(Θ)` contained in infinitely many balls of `Θ`. -/
def lim (Θ : OpenBallTree) : Set Plane := {x ∈ Θ.root.toSet | (Θ.ancestors x).Infinite}

/-- `dom(Θ)`: points of `root(Θ)` contained in finitely many balls of `Θ`. -/
def dom (Θ : OpenBallTree) : Set Plane := {x ∈ Θ.root.toSet | (Θ.ancestors x).Finite}

lemma dom_eq_diff_lim (Θ : OpenBallTree) : Θ.dom = Θ.root.toSet \ Θ.lim := by
  ext x; simp only [dom, lim, Set.Infinite, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto

lemma mem_lim_iff {Θ : OpenBallTree} {x : Plane} :
    x ∈ Θ.lim ↔ x ∈ Θ.root.toSet ∧ x ∉ Θ.dom := by
  simp only [dom, lim, Set.Infinite, Set.mem_ofPred_eq]; tauto

lemma mem_dom_of_finite {Θ : OpenBallTree} (hfin : Θ.balls.Finite) {x : Plane}
    (hx : x ∈ Θ.root.toSet) : x ∈ Θ.dom :=
  ⟨hx, hfin.subset (fun _ hB ↦ hB.1)⟩

lemma exists_minBall_spec (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.dom) :
    ∃ B ∈ Θ.ancestors x, ∀ B' ∈ Θ.ancestors x, Θ.depth B' ≤ Θ.depth B := by
  let S : Finset OpenBall := hx.2.toFinset
  have hS : S.Nonempty := ⟨Θ.root, hx.2.mem_toFinset.mpr ⟨Θ.root_mem, hx.1⟩⟩
  obtain ⟨B, hBS, hmax⟩ := S.exists_max_image Θ.depth hS
  exact ⟨B, hx.2.mem_toFinset.mp hBS, fun B' hB' ↦ hmax B' (hx.2.mem_toFinset.mpr hB')⟩

/-- Minimum ball `θ(x)` containing `x ∈ dom(Θ)`. -/
noncomputable def minBall (Θ : OpenBallTree) (x : Plane) (hx : x ∈ Θ.dom) : OpenBall :=
  (Θ.exists_minBall_spec hx).choose

lemma minBall_mem_ancestors (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.dom) :
    Θ.minBall x hx ∈ Θ.ancestors x := (Θ.exists_minBall_spec hx).choose_spec.1

lemma minBall_max_depth (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.dom)
    {B : OpenBall} (hB : B ∈ Θ.ancestors x) : Θ.depth B ≤ Θ.depth (Θ.minBall x hx) :=
  (Θ.exists_minBall_spec hx).choose_spec.2 B hB

lemma minBall_subset_of_mem_ancestors (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.dom)
    {B : OpenBall} (hB : B ∈ Θ.ancestors x) : (Θ.minBall x hx).toSet ⊆ B.toSet := by
  have hmax := Θ.minBall_max_depth hx hB
  rcases Θ.ancestors_total (Θ.minBall_mem_ancestors hx) hB with hsub | hsub
  · exact hsub
  · by_cases hEq : B.toSet = (Θ.minBall x hx).toSet
    · exact hEq.ge
    · exfalso
      have hss : B.toSet ⊂ (Θ.minBall x hx).toSet :=
        ⟨hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
      have hlt : Θ.depth (Θ.minBall x hx) < Θ.depth B :=
        Θ.depth_lt_of_ssubset (Θ.minBall_mem_ancestors hx).1 hss
      omega

/-- Minimum ball `θ(x)` when `Θ.balls.Finite` and `x ∈ Θ.root.toSet`. -/
noncomputable def minBallOfFinite (Θ : OpenBallTree) (hfin : Θ.balls.Finite) (x : Plane)
    (hx : x ∈ Θ.root.toSet) : OpenBall :=
  Θ.minBall x (Θ.mem_dom_of_finite hfin hx)

lemma minBallOfFinite_eq_minBall (Θ : OpenBallTree) (hfin : Θ.balls.Finite) (x : Plane)
    (hx : x ∈ Θ.root.toSet) :
    Θ.minBallOfFinite hfin x hx = Θ.minBall x (Θ.mem_dom_of_finite hfin hx) := rfl

lemma minBall_eq_of_subset_and_mem {Θ : OpenBallTree} {x : Plane} (hx : x ∈ Θ.dom)
    {B : OpenBall} (hB : B ∈ Θ.ancestors x)
    (hmin : ∀ B' ∈ Θ.ancestors x, B.toSet ⊆ B'.toSet) : Θ.minBall x hx = B :=
  OpenBall.toSet_inj (Set.Subset.antisymm
    (Θ.minBall_subset_of_mem_ancestors hx hB) (hmin _ (Θ.minBall_mem_ancestors hx)))

lemma exists_ancestors_depth (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) :
    ∀ n : ℕ, ∃ B ∈ Θ.ancestors x, Θ.depth B = n := by
  intro n; induction n with
  | zero => exact ⟨Θ.root, ⟨Θ.root_mem, hx.1⟩, Θ.depth_root⟩
  | succ n ih =>
    obtain ⟨B, hB, hdep⟩ := ih
    have hbelow : {B' ∈ Θ.ancestors x | B'.toSet ⊂ B.toSet}.Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : Θ.ancestors x ⊆ {B' ∈ Θ.balls | B.toSet ⊆ B'.toSet} := by
        intro B' hB'; refine ⟨hB'.1, ?_⟩
        rcases Θ.ancestors_total hB hB' with h | h
        · exact h
        · by_cases hEq : B'.toSet = B.toSet
          · exact hEq.ge
          · exfalso
            have hmem : B' ∈ ({B' ∈ Θ.ancestors x | B'.toSet ⊂ B.toSet} : Set OpenBall) :=
              ⟨hB', h, fun h2 ↦ hEq (Set.Subset.antisymm h h2)⟩
            rw [hne] at hmem; exact hmem
      exact hx.2 (Θ.supersets_finite.subset hsub)
    let P : ℕ → Prop :=
      fun d ↦ ∃ B' ∈ Θ.ancestors x, B'.toSet ⊂ B.toSet ∧ Θ.depth B' = d
    have hP : ∃ d, P d := let ⟨B', hB', hss⟩ := hbelow; ⟨Θ.depth B', B', hB', hss, rfl⟩
    classical
    let d := Nat.find hP
    obtain ⟨B', hB', hss, hd⟩ := Nat.find_spec hP
    have hset : (Θ.strictSupersets_finite B').toFinset =
        insert B (Θ.strictSupersets_finite B).toFinset := by
      ext B''
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hB'', hss''⟩
        have hB''_anc : B'' ∈ Θ.ancestors x := ⟨hB'', hss''.1 hB'.2⟩
        rcases Θ.ancestors_total hB hB''_anc with hsub | hsub
        · by_cases hEq : B.toSet = B''.toSet
          · left; exact OpenBall.toSet_inj hEq.symm
          · right; exact ⟨hB'', hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
        · by_cases hEq : B''.toSet = B.toSet
          · left; exact OpenBall.toSet_inj hEq
          · exfalso
            have hlt : Θ.depth B'' < Θ.depth B' := Θ.depth_lt_of_ssubset hB'' hss''
            have hss' : B''.toSet ⊂ B.toSet :=
              ⟨hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
            have hmin : d ≤ Θ.depth B'' := Nat.find_min' hP ⟨B'', hB''_anc, hss', rfl⟩
            omega
      · rintro (rfl | ⟨hB'', hss''⟩)
        · exact ⟨hB.1, hss⟩
        · exact ⟨hB'', ssubset_trans hss hss''⟩
    have hB_not : B ∉ (Θ.strictSupersets_finite B).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact fun h ↦ h.2.2 Set.Subset.rfl
    have hdep' : Θ.depth B' = n + 1 := by
      calc Θ.depth B' = (Θ.strictSupersets_finite B').toFinset.card := rfl
        _ = (insert B (Θ.strictSupersets_finite B).toFinset).card := by rw [hset]
        _ = Θ.depth B + 1 := Finset.card_insert_of_notMem hB_not
        _ = n + 1 := by rw [hdep]
    exact ⟨B', hB', hdep'⟩

/-- The strictly decreasing sequence `θ_n(x)` of balls containing `x ∈ lim(Θ)`. -/
noncomputable def chainSeq (Θ : OpenBallTree) (x : Plane) (hx : x ∈ Θ.lim) (n : ℕ) :
    OpenBall := (Θ.exists_ancestors_depth hx n).choose

lemma chainSeq_mem_ancestors (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) (n : ℕ) :
    Θ.chainSeq x hx n ∈ Θ.ancestors x := (Θ.exists_ancestors_depth hx n).choose_spec.1

lemma chainSeq_depth (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) (n : ℕ) :
    Θ.depth (Θ.chainSeq x hx n) = n := (Θ.exists_ancestors_depth hx n).choose_spec.2

lemma chainSeq_eq_of_mem_ancestors (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim)
    {B : OpenBall} (hB : B ∈ Θ.ancestors x) : Θ.chainSeq x hx (Θ.depth B) = B := by
  have h1 := Θ.chainSeq_mem_ancestors hx (Θ.depth B)
  have hd1 := Θ.chainSeq_depth hx (Θ.depth B)
  rcases Θ.ancestors_total h1 hB with hsub | hsub
  · by_cases hEq : (Θ.chainSeq x hx (Θ.depth B)).toSet = B.toSet
    · exact OpenBall.toSet_inj hEq
    · exfalso
      have := Θ.depth_lt_of_ssubset hB.1 ⟨hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
      omega
  · by_cases hEq : B.toSet = (Θ.chainSeq x hx (Θ.depth B)).toSet
    · exact OpenBall.toSet_inj hEq.symm
    · exfalso
      have := Θ.depth_lt_of_ssubset h1.1 ⟨hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
      omega

lemma chainSeq_ssubset_succ (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) (n : ℕ) :
    (Θ.chainSeq x hx (n + 1)).toSet ⊂ (Θ.chainSeq x hx n).toSet := by
  have h1 := Θ.chainSeq_mem_ancestors hx (n + 1)
  have h0 := Θ.chainSeq_mem_ancestors hx n
  have hd1 := Θ.chainSeq_depth hx (n + 1)
  have hd0 := Θ.chainSeq_depth hx n
  rcases Θ.ancestors_total h1 h0 with hsub | hsub
  · refine ⟨hsub, fun h2 ↦ ?_⟩
    have := OpenBall.toSet_inj (Set.Subset.antisymm hsub h2); rw [this] at hd1; omega
  · exfalso
    by_cases hEq : (Θ.chainSeq x hx n).toSet = (Θ.chainSeq x hx (n + 1)).toSet
    · have := OpenBall.toSet_inj hEq; rw [this] at hd0; omega
    · have := Θ.depth_lt_of_ssubset h1.1 ⟨hsub, fun h2 ↦ hEq (Set.Subset.antisymm hsub h2)⟩
      omega

lemma chainSeq_inj (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) :
    Function.Injective (Θ.chainSeq x hx) := by
  intro m n hEq; have := congrArg Θ.depth hEq
  rwa [Θ.chainSeq_depth hx m, Θ.chainSeq_depth hx n] at this

theorem chainSeq_tendsto_diam_zero (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) :
    Filter.Tendsto (fun n ↦ (Θ.chainSeq x hx n).diam) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hfin : {n : ℕ | ε ≤ (Θ.chainSeq x hx n).diam}.Finite :=
    Set.Finite.of_finite_image ((Θ.finite_diam_ge ε hε).subset
      (by rintro _ ⟨n, hn, rfl⟩; exact ⟨(Θ.chainSeq_mem_ancestors hx n).1, hn⟩))
      (fun _ _ _ _ h ↦ Θ.chainSeq_inj hx h)
  by_cases hne : {n : ℕ | ε ≤ (Θ.chainSeq x hx n).diam}.Nonempty
  · obtain ⟨N, hN⟩ := hfin.bddAbove; refine ⟨N + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (Θ.chainSeq x hx n).diam_pos]
    by_contra hge; push Not at hge; exact absurd (hN hge) (by omega)
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (Θ.chainSeq x hx n).diam_pos]
    by_contra hge; push Not at hge; exact hne ⟨n, hge⟩

theorem iInter_chainSeq_eq_singleton (Θ : OpenBallTree) {x : Plane} (hx : x ∈ Θ.lim) :
    ⋂ n : ℕ, (Θ.chainSeq x hx n).toSet = {x} := by
  ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hy; by_contra hne
    have hd : 0 < dist y x := dist_pos.mpr hne
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (Θ.chainSeq_tendsto_diam_zero hx)) (dist y x) hd
    have h1 : (Θ.chainSeq x hx N).diam < dist y x := by
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (Θ.chainSeq x hx N).diam_pos] at this
    exact absurd ((Θ.chainSeq x hx N).dist_lt_diam (hy N) (Θ.chainSeq_mem_ancestors hx N).2)
      (not_lt_of_ge h1.le)
  · rintro rfl n; exact (Θ.chainSeq_mem_ancestors hx n).2

end OpenBallTree

/-- Continuity of `ω : Θ → W` in the Alexandrov topology of `(W, R)`:
`B₂ ⊆ B₁ → R (ω B₁) (ω B₂)`. -/
def IsBallTreeCont {W : Type*} (R : W → W → Prop) (Θ : OpenBallTree)
    (ω : OpenBall → W) : Prop :=
  ∀ B₁ ∈ Θ.balls, ∀ B₂ ∈ Θ.balls, B₂.toSet ⊆ B₁.toSet → R (ω B₁) (ω B₂)

lemma isBallTreeCont_def {W : Type*} (R : W → W → Prop) (Θ : OpenBallTree)
    (ω : OpenBall → W) :
    IsBallTreeCont R Θ ω =
      (∀ B₁ ∈ Θ.balls, ∀ B₂ ∈ Θ.balls,
        B₂.toSet ⊆ B₁.toSet → R (ω B₁) (ω B₂)) :=
  rfl

@[simp, grind =] lemma isBallTreeCont_iff {W : Type*} (R : W → W → Prop) (Θ : OpenBallTree)
    (ω : OpenBall → W) :
    IsBallTreeCont R Θ ω ↔
      ∀ B₁ ∈ Θ.balls, ∀ B₂ ∈ Θ.balls,
        B₂.toSet ⊆ B₁.toSet → R (ω B₁) (ω B₂) :=
  Iff.rfl

/-- The induced map `dotOmega : root(Θ) → W` (`\dot\omega` in `DTLR2.tex` Section 3). -/
noncomputable def dotOmega {W : Type*} (lim : (ℕ → W) → W) (Θ : OpenBallTree)
    (ω : OpenBall → W) (x : Θ.root.toSet) : W :=
  @dite W (x.1 ∈ Θ.dom) (Classical.propDecidable _)
    (fun hd ↦ ω (Θ.minBall x.1 hd))
    (fun hd ↦ lim (fun n ↦ ω (Θ.chainSeq x.1 (Θ.mem_lim_iff.mpr ⟨x.2, hd⟩) n)))

lemma dotOmega_of_dom {W : Type*} (lim : (ℕ → W) → W) (Θ : OpenBallTree)
    (ω : OpenBall → W) {x : Θ.root.toSet} (hd : x.1 ∈ Θ.dom) :
    dotOmega lim Θ ω x = ω (Θ.minBall x.1 hd) := by
  dsimp only [dotOmega]; exact dite_eq_left hd

lemma dotOmega_of_finite {W : Type*} (lim : (ℕ → W) → W) (Θ : OpenBallTree)
    (hΘ : Θ.balls.Finite) (ω : OpenBall → W) {x : Plane} (hx : x ∈ Θ.root.toSet) :
    dotOmega lim Θ ω ⟨x, hx⟩ = ω (Θ.minBallOfFinite hΘ x hx) := by
  dsimp only [dotOmega, OpenBallTree.minBallOfFinite]
  exact dite_eq_left (Θ.mem_dom_of_finite hΘ hx)

lemma dotOmega_of_lim {W : Type*} (lim : (ℕ → W) → W) (Θ : OpenBallTree)
    (ω : OpenBall → W) {x : Θ.root.toSet} (hl : x.1 ∈ Θ.lim) :
    dotOmega lim Θ ω x = lim (fun n ↦ ω (Θ.chainSeq x.1 hl n)) := by
  have hd : x.1 ∉ Θ.dom := (Θ.mem_lim_iff.mp hl).2
  dsimp only [dotOmega]; exact dite_eq_right hd

lemma rel_dotOmega_of_mem_ancestors {W : Type*} {R : W → W → Prop}
    {lim : (ℕ → W) → W} (hlim : HasLimitMap R lim) {Θ : OpenBallTree} {ω : OpenBall → W}
    (hω : IsBallTreeCont R Θ ω) {x : Θ.root.toSet} {B : OpenBall}
    (hB : B ∈ Θ.ancestors x.1) :
    R (ω B) (dotOmega lim Θ ω x) := by
  by_cases hd : x.1 ∈ Θ.dom
  · rw [dotOmega_of_dom lim Θ ω hd]
    exact hω B hB.1 (Θ.minBall x.1 hd) (Θ.minBall_mem_ancestors hd).1
      (Θ.minBall_subset_of_mem_ancestors hd hB)
  · have hl : x.1 ∈ Θ.lim := Θ.mem_lim_iff.mpr ⟨x.2, hd⟩
    rw [dotOmega_of_lim lim Θ ω hl]
    have hmono : IsRMonotoneSeq R (fun n ↦ ω (Θ.chainSeq x.1 hl n)) := fun n ↦
      hω _ (Θ.chainSeq_mem_ancestors hl n).1 _ (Θ.chainSeq_mem_ancestors hl (n + 1)).1
        (Θ.chainSeq_ssubset_succ hl n).1
    rw [← Θ.chainSeq_eq_of_mem_ancestors hl hB]
    exact hlim.rel_limit hmono (Θ.depth B)

/-- **Lemma (`DTLR2.tex:223`)**: If `ω : Θ → W` is continuous, then `dotOmega : root(Θ) → W`
is continuous into the Alexandrov topology of `(W, R)`. -/
theorem dotOmega_continuous {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    {lim : (ℕ → W) → W} (hlim : HasLimitMap R lim) (Θ : OpenBallTree) (ω : OpenBall → W)
    (hω : IsBallTreeCont R Θ ω) :
    @Continuous Θ.root.toSet W _ (KripkeFrame.alexandrovTopology R) (dotOmega lim Θ ω) := by
  rw [@continuous_def Θ.root.toSet W _ (KripkeFrame.alexandrovTopology R)]
  intro U hU; rw [KripkeFrame.isOpen_alexandrovTopology_iff] at hU
  rw [isOpen_iff_forall_mem_open]; intro x hxU
  have hB : ∃ B ∈ Θ.ancestors x.1, R (dotOmega lim Θ ω x) (ω B) := by
    by_cases hd : x.1 ∈ Θ.dom
    · exact ⟨Θ.minBall x.1 hd, Θ.minBall_mem_ancestors hd,
        by rw [dotOmega_of_dom lim Θ ω hd]; exact Std.Refl.refl _⟩
    · have hl : x.1 ∈ Θ.lim := Θ.mem_lim_iff.mpr ⟨x.2, hd⟩
      have hmono : IsRMonotoneSeq R (fun n ↦ ω (Θ.chainSeq x.1 hl n)) := fun n ↦
        hω _ (Θ.chainSeq_mem_ancestors hl n).1 _ (Θ.chainSeq_mem_ancestors hl (n + 1)).1
          (Θ.chainSeq_ssubset_succ hl n).1
      obtain ⟨N, hN⟩ := hlim.eventually_limit_rel hmono
      exact ⟨Θ.chainSeq x.1 hl N, Θ.chainSeq_mem_ancestors hl N,
        by rw [dotOmega_of_lim lim Θ ω hl]; exact hN N le_rfl⟩
  obtain ⟨B, hB, hRxB⟩ := hB
  refine ⟨Subtype.val ⁻¹' B.toSet, fun y hyB ↦ ?_,
    B.isOpen_toSet.preimage continuous_subtype_val, hB.2⟩
  exact hU hxU (IsTrans.trans _ _ _ hRxB (rel_dotOmega_of_mem_ancestors hlim hω ⟨hB.1, hyB⟩))

end OpenBallTrees

/-! ### Tree interior and constancy of $\dot\omega$ on connected components -/

section TreeInterior

/-- The interior `Θ° = root(Θ) \ ⋃_{B ∈ Θ} ∂B` of an open ball tree (`DTLR2.tex:275`). -/
noncomputable def OpenBallTree.treeInterior (Θ : OpenBallTree) : Set Plane :=
  Θ.root.toSet \ ⋃ B ∈ Θ.balls, frontier B.toSet

lemma OpenBallTree.treeInterior_def (Θ : OpenBallTree) :
    Θ.treeInterior = Θ.root.toSet \ ⋃ B ∈ Θ.balls, frontier B.toSet := rfl

@[simp, grind =] lemma OpenBallTree.mem_treeInterior {Θ : OpenBallTree} {x : Plane} :
    x ∈ Θ.treeInterior ↔
      x ∈ Θ.root.toSet ∧ x ∉ ⋃ B ∈ Θ.balls, frontier B.toSet := Iff.rfl

lemma OpenBallTree.treeInterior_subset_root (Θ : OpenBallTree) :
    Θ.treeInterior ⊆ Θ.root.toSet := Set.sdiff_subset

theorem isOpen_treeInterior {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) :
    IsOpen Θ.treeInterior :=
  Θ.root.isOpen_toSet.sdiff (hΘ.isClosed_biUnion (fun _ _ ↦ isClosed_frontier))

lemma isOpen_treeInterior_fiber {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) (B : OpenBall) :
    IsOpen {x : Plane | ∃ hx : x ∈ Θ.treeInterior,
      Θ.minBallOfFinite hΘ x (Θ.treeInterior_subset_root hx) = B} := by
  by_cases hB : B ∈ Θ.balls
  · have hEq :
        {x : Plane | ∃ hx : x ∈ Θ.treeInterior,
          Θ.minBallOfFinite hΘ x (Θ.treeInterior_subset_root hx) = B} =
        (Θ.treeInterior ∩ B.toSet) \
          ⋃ (B' ∈ Θ.balls) (_ : B'.toSet ⊂ B.toSet), closure B'.toSet := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
        not_exists, not_and]
      constructor
      · rintro ⟨hx, hmin⟩
        have hxdom := Θ.mem_dom_of_finite hΘ (Θ.treeInterior_subset_root hx)
        have hanc := Θ.minBall_mem_ancestors hxdom
        have hmin' : Θ.minBall x hxdom = B := hmin
        rw [hmin'] at hanc
        refine ⟨⟨hx, hanc.2⟩, fun B' hB' hss hcl ↦ ?_⟩
        have hnot_fr : x ∉ frontier B'.toSet := fun hfr ↦ hx.2 (Set.mem_biUnion hB' hfr)
        have hxB' : x ∈ B'.toSet := by
          by_contra hn; exact hnot_fr ⟨hcl, fun hi ↦ hn (B'.isOpen_toSet.interior_eq ▸ hi)⟩
        have hsub := Θ.minBall_subset_of_mem_ancestors hxdom ⟨hB', hxB'⟩
        rw [hmin'] at hsub; exact hss.2 hsub
      · rintro ⟨⟨hx, hxB⟩, hnot⟩
        refine ⟨hx, ?_⟩
        have hxdom := Θ.mem_dom_of_finite hΘ (Θ.treeInterior_subset_root hx)
        have hmin_anc := Θ.minBall_mem_ancestors hxdom
        have hsub := Θ.minBall_subset_of_mem_ancestors hxdom ⟨hB, hxB⟩
        by_contra hne
        have hss : (Θ.minBall x hxdom).toSet ⊂ B.toSet :=
          ⟨hsub, fun h2 ↦ hne (OpenBall.toSet_inj (Set.Subset.antisymm hsub h2))⟩
        exact hnot (Θ.minBall x hxdom) hmin_anc.1 hss (subset_closure hmin_anc.2)
    rw [hEq]
    exact ((isOpen_treeInterior hΘ).inter B.isOpen_toSet).sdiff
      (hΘ.isClosed_biUnion fun _ _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  · have hEmpty :
        {x : Plane | ∃ hx : x ∈ Θ.treeInterior,
          Θ.minBallOfFinite hΘ x (Θ.treeInterior_subset_root hx) = B} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro hx hmin
      have hanc :=
        Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ (Θ.treeInterior_subset_root hx))
      have hmin' : Θ.minBall x _ = B := hmin; rw [hmin'] at hanc; exact hB hanc.1
    rw [hEmpty]; exact isOpen_empty

/-- For a finite `OpenBallTree`, `dotOmega` is constant on each connected subset of
`Θ.treeInterior` (`DTLR2.tex:296`). -/
theorem dotOmega_const_on_connected {W : Type*} (lim : (ℕ → W) → W) {Θ : OpenBallTree}
    (hΘ : Θ.balls.Finite) (ω : OpenBall → W) {C : Set Plane} (hCsub : C ⊆ Θ.treeInterior)
    (hCconn : IsPreconnected C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    dotOmega lim Θ ω ⟨x, Θ.treeInterior_subset_root (hCsub hx)⟩ =
      dotOmega lim Θ ω ⟨y, Θ.treeInterior_subset_root (hCsub hy)⟩ := by
  let hx0 := hCsub hx
  let B := Θ.minBallOfFinite hΘ x (Θ.treeInterior_subset_root hx0)
  let A : Set Plane := {z : Plane | ∃ hz : z ∈ Θ.treeInterior,
    Θ.minBallOfFinite hΘ z (Θ.treeInterior_subset_root hz) = B}
  let D : Set Plane := ⋃ (B' ∈ hΘ.toFinset) (_ : B' ≠ B),
    {z : Plane | ∃ hz : z ∈ Θ.treeInterior,
      Θ.minBallOfFinite hΘ z (Θ.treeInterior_subset_root hz) = B'}
  have hDisj : Disjoint A D := by
    rw [Set.disjoint_left]; rintro z ⟨_, hzEq⟩ hzD
    simp only [D, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hzD
    obtain ⟨B', _, hne, _, hEq⟩ := hzD; exact hne (hEq.symm.trans hzEq)
  have hCov : C ⊆ A ∪ D := fun z hzC ↦ by
    have hz := hCsub hzC
    let Bz := Θ.minBallOfFinite hΘ z (Θ.treeInterior_subset_root hz)
    by_cases hEq : Bz = B
    · exact Or.inl ⟨hz, hEq⟩
    · refine Or.inr ?_; simp only [D, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      have hanc :=
        Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ (Θ.treeInterior_subset_root hz))
      exact ⟨Bz, hΘ.mem_toFinset.mpr hanc.1, hEq, hz, rfl⟩
  have hCA : C ⊆ A := hCconn.subset_left_of_subset_union (isOpen_treeInterior_fiber hΘ B)
    (isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_treeInterior_fiber hΘ _)
    hDisj hCov ⟨x, hx, hx0, rfl⟩
  obtain ⟨hy0, hyEq⟩ := hCA hy
  rw [dotOmega_of_finite lim Θ hΘ ω (Θ.treeInterior_subset_root hx0),
    dotOmega_of_finite lim Θ hΘ ω (Θ.treeInterior_subset_root hy0), hyEq]

end TreeInterior

end Papers.arxiv_2611_12499
