module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.QuasiMetric.StrongPlasticity
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Strong Plasticity of Unit Spheres of Hilbert Spaces

This module formalizes Section 2 of Maksym Levchenko and Olesia Zavarzina, *On the plasticity of
the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`).

We establish the unit-sphere characterizations of strict convexity on real normed spaces
(`strictConvexSpace_iff_extremePoints_closedBall_eq_sphere`, `eq_neg_of_norm_sub_eq_two_sphere`,
`strictConvexSpace_iff_sphere_norm_sub_eq_two`), prove that non-contractive self-maps and bijective
non-expansive self-maps of the unit sphere of a strictly convex real normed space commute with the
antipodal map (`map_neg_of_noncontractive_sphere`, `map_neg_of_bijective_nonexpansive_sphere`), and
deduce from the parallelogram law that every non-contractive self-map (and hence every bijective
non-expansive self-map) of the unit sphere of a real inner product space is an isometry. In
particular, the unit sphere of every real inner product space — and thus of every real Hilbert
space — is strongly plastic (`isStronglyPlastic_hilbertSphere`) and plastic
(`isPlastic_hilbertSphere`). Finally, we instantiate strong plasticity on the complete
infinite-dimensional sequence space $\ell_2(\mathbb{N}, \mathbb{R})$
(`isStronglyPlastic_l2Sphere`) alongside a proof that its unit sphere is not totally bounded
(`not_totallyBounded_l2Sphere`).

## Main declarations

- `Papers.arxiv_2605_06622.strictConvexSpace_iff_extremePoints_closedBall_eq_sphere`: a
  nontrivial real normed space is strictly convex if and only if the extreme points of its closed
  unit ball coincide with its unit sphere (making the standard $X \ne \{0\}$ convention explicit via
  `[Nontrivial X]`, since $S_{\{0\}} = \emptyset$ while $\mathrm{ext}(B_{\{0\}}) = \{0\}$).
- `Papers.arxiv_2605_06622.eq_neg_of_norm_sub_eq_two_sphere`,
  `Papers.arxiv_2605_06622.strictConvexSpace_iff_sphere_norm_sub_eq_two`: a real normed space is
  strictly convex if and only if $\|x - y\| = 2$ implies $y = -x$ for all $x, y$ on the unit
  sphere.
- `Papers.arxiv_2605_06622.map_neg_of_noncontractive_sphere`,
  `Papers.arxiv_2605_06622.map_neg_of_bijective_nonexpansive_sphere`: non-contractive self-maps
  and bijective non-expansive self-maps of the unit sphere of a strictly convex real normed space
  preserve antipodal pairs ($F(-x) = -F(x)$).
- `Papers.arxiv_2605_06622.isometry_of_noncontractive_hilbertSphere`,
  `Papers.arxiv_2605_06622.isStronglyPlastic_hilbertSphere`: every non-contractive self-map of
  the unit sphere of a real inner product space is an `Isometry`, so the unit sphere is strongly
  plastic (`Metric.IsStronglyPlastic`).
- `Papers.arxiv_2605_06622.isometry_of_bijective_nonexpansive_hilbertSphere`,
  `Papers.arxiv_2605_06622.isPlastic_hilbertSphere`: every bijective non-expansive self-map of
  the unit sphere of a real inner product space is an `Isometry`, so the unit sphere is plastic
  (`Metric.IsPlastic`).
- `Papers.arxiv_2605_06622.isStronglyPlastic_l2Sphere`,
  `Papers.arxiv_2605_06622.not_totallyBounded_l2Sphere`: intended-domain witnesses showing that
  the unit sphere of $\ell_2(\mathbb{N}, \mathbb{R})$ is strongly plastic while failing to be
  totally bounded.

## Source correspondence

- `SpheresPlasticity.tex`, Section 2:
  - Introductory characterizations of strict convexity (line 90):
    `strictConvexSpace_iff_extremePoints_closedBall_eq_sphere`,
    `eq_neg_of_norm_sub_eq_two_sphere`, `strictConvexSpace_iff_sphere_norm_sub_eq_two`.
  - Antipodal preservation lemma on strictly convex spheres (lines 91–99):
    `map_neg_of_noncontractive_sphere`, `map_neg_of_bijective_nonexpansive_sphere`.
  - Isometry theorem for non-expansive bijections and strong plasticity corollary on Hilbert
    spheres (lines 101–112): `isometry_of_noncontractive_hilbertSphere`,
    `isStronglyPlastic_hilbertSphere`, `isometry_of_bijective_nonexpansive_hilbertSphere`,
    `isPlastic_hilbertSphere`, `isStronglyPlastic_l2Sphere`, `not_totallyBounded_l2Sphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Metric PaperLib.Metric

/-! ### Strict Convexity Characterizations on the Unit Sphere -/

section StrictConvexSphere

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A nontrivial real normed space $X$ is strictly convex if and only if the set of extreme points
of its closed unit ball coincides with its unit sphere. -/
theorem strictConvexSpace_iff_extremePoints_closedBall_eq_sphere [Nontrivial X] :
    StrictConvexSpace ℝ X ↔
      Set.extremePoints ℝ (closedBall (0 : X) 1) = sphere (0 : X) 1 := by
  refine ⟨fun _ ↦ StrictConvexSpace.extremePoints_closedBall_eq_sphere, fun h ↦ ?_⟩
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hadd ↦ hne ?_
  let m : X := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_norm : ‖m‖ = 1 := by
    rw [show m = (1 / 2 : ℝ) • (x + y) from (smul_add (1 / 2 : ℝ) x y).symm,
      norm_smul, Real.norm_of_nonneg (by positivity), hadd]
    norm_num
  have hm_ext : m ∈ Set.extremePoints ℝ (closedBall (0 : X) 1) := by
    rw [h]
    exact mem_sphere_zero_iff_norm.mpr hm_norm
  have hx_cb : x ∈ closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx.le
  have hy_cb : y ∈ closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hy.le
  have hm_seg : m ∈ openSegment ℝ x y :=
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, rfl⟩
  have hxm : x = m := hm_ext.2 hx_cb hy_cb hm_seg
  have h2 := congrArg ((2 : ℝ) • ·) hxm
  simp only [m, smul_add, smul_smul] at h2
  norm_num at h2
  rw [two_smul] at h2
  exact add_left_cancel h2

/-- In a strictly convex real normed space $X$, if two points $x, y$ on the unit sphere satisfy
$\|x - y\| = 2$, then $y = -x$. -/
theorem eq_neg_of_norm_sub_eq_two_sphere [StrictConvexSpace ℝ X] {x y : sphere (0 : X) 1}
    (h : ‖(x : X) - y‖ = 2) : y = -x := by
  have hx : ‖(x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hny : ‖-(y : X)‖ = 1 := by rw [norm_neg, mem_sphere_zero_iff_norm.mp y.2]
  have hadd : ‖(x : X) + -(y : X)‖ = ‖(x : X)‖ + ‖-(y : X)‖ := by
    rw [← sub_eq_add_neg, h, hx, hny]
    norm_num
  have hxy : (x : X) = -(y : X) := eq_of_norm_eq_of_norm_add_eq (hx.trans hny.symm) hadd
  ext
  simpa only [coe_neg_sphere, neg_neg] using congrArg Neg.neg hxy.symm

/-- A real normed space $X$ is strictly convex if and only if $\|x - y\| = 2$ implies $y = -x$ for
every $x, y$ in the unit sphere of $X$. -/
theorem strictConvexSpace_iff_sphere_norm_sub_eq_two :
    StrictConvexSpace ℝ X ↔
      ∀ x y : sphere (0 : X) 1, ‖(x : X) - y‖ = 2 → y = -x := by
  refine ⟨fun _ _ _ h ↦ eq_neg_of_norm_sub_eq_two_sphere h, fun h ↦ ?_⟩
  refine StrictConvexSpace.of_norm_add_ne_two fun {u v} hu hv hne hadd ↦ hne ?_
  let x : sphere (0 : X) 1 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let y : sphere (0 : X) 1 := ⟨-v, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hv])⟩
  have hsub : ‖(x : X) - y‖ = 2 := by
    simpa only [x, y, sub_neg_eq_add] using hadd
  have hyx : (-v : X) = -u := congrArg Subtype.val (h x y hsub)
  exact neg_inj.mp hyx.symm

/-- Every non-contractive self-map $F$ of the unit sphere of a strictly convex real normed space
preserves antipodal pairs: $F(-x) = -F(x)$ for all $x$ on the unit sphere. -/
theorem map_neg_of_noncontractive_sphere [StrictConvexSpace ℝ X]
    {F : sphere (0 : X) 1 → sphere (0 : X) 1}
    (hnc : ∀ x y, dist x y ≤ dist (F x) (F y)) (x : sphere (0 : X) 1) :
    F (-x) = -F x := by
  have hx : ‖(x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hFx : ‖(F x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp (F x).2
  have hFnx : ‖(F (-x) : X)‖ = 1 := mem_sphere_zero_iff_norm.mp (F (-x)).2
  have hdist_x : dist x (-x) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add, ← two_smul ℝ (x : X),
      norm_smul, Real.norm_of_nonneg (by positivity), hx, mul_one]
  have hge : 2 ≤ ‖(F x : X) - F (-x)‖ := by
    simpa only [hdist_x, Subtype.dist_eq, dist_eq_norm] using hnc x (-x)
  have hle : ‖(F x : X) - F (-x)‖ ≤ 2 := by
    linarith [norm_sub_le (F x : X) (F (-x) : X)]
  exact eq_neg_of_norm_sub_eq_two_sphere (le_antisymm hle hge)

/-- Every bijective non-expansive self-map $F$ of the unit sphere of a strictly convex real normed
space preserves antipodal pairs: $F(-x) = -F(x)$ for all $x$ on the unit sphere. -/
theorem map_neg_of_bijective_nonexpansive_sphere [StrictConvexSpace ℝ X]
    {F : sphere (0 : X) 1 → sphere (0 : X) 1} (hF : Function.Bijective F)
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (x : sphere (0 : X) 1) :
    F (-x) = -F x := by
  let e : sphere (0 : X) 1 ≃ sphere (0 : X) 1 := Equiv.ofBijective F hF
  have hnc : ∀ u v : sphere (0 : X) 1, dist u v ≤ dist (e.symm u) (e.symm v) := fun u v ↦ by
    simpa only [e, Equiv.ofBijective_apply_symm_apply] using hne (e.symm u) (e.symm v)
  have hsymm := map_neg_of_noncontractive_sphere hnc (F x)
  have hx : e.symm (F x) = x := by
    simpa only [e, Equiv.ofBijective_apply] using e.symm_apply_apply x
  rw [hx] at hsymm
  simpa only [e, Equiv.ofBijective_apply_symm_apply] using (congrArg F hsymm).symm

end StrictConvexSphere

/-! ### Strong Plasticity of Unit Spheres of Real Inner Product and Hilbert Spaces -/

section HilbertSphere

/-- Every non-contractive self-map $F$ of the unit sphere of a real inner product space (in
particular, any real Hilbert space) is an `Isometry`. -/
theorem isometry_of_noncontractive_hilbertSphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : sphere (0 : H) 1 → sphere (0 : H) 1}
    (hnc : ∀ x y, dist x y ≤ dist (F x) (F y)) : Isometry F := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hx : ‖(x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : H)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hFx : ‖(F x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp (F x).2
  have hFy : ‖(F y : H)‖ = 1 := mem_sphere_zero_iff_norm.mp (F y).2
  have hsub : ‖(x : H) - y‖ ≤ ‖(F x : H) - F y‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hnc x y
  have hadd : ‖(x : H) + y‖ ≤ ‖(F x : H) + F y‖ := by
    have hny := hnc x (-y)
    rw [map_neg_of_noncontractive_sphere hnc y] at hny
    simpa only [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add] using hny
  have hsub_sq : ‖(x : H) - y‖ ^ 2 ≤ ‖(F x : H) - F y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hadd_sq : ‖(x : H) + y‖ ^ 2 ≤ ‖(F x : H) + F y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hadd 2
  have hpar_xy : ‖(x : H) + y‖ ^ 2 + ‖(x : H) - y‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℝ (x : H) y, hx, hy]
    norm_num
  have hpar_F : ‖(F x : H) + F y‖ ^ 2 + ‖(F x : H) - F y‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℝ (F x : H) (F y), hFx, hFy]
    norm_num
  have hsq_eq : ‖(F x : H) - F y‖ ^ 2 = ‖(x : H) - y‖ ^ 2 := by linarith
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

/-- The unit sphere of any real inner product space $H$ (in particular, any real Hilbert space) is
strongly plastic. -/
theorem isStronglyPlastic_hilbertSphere (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsStronglyPlastic (sphere (0 : H) 1) :=
  isStronglyPlastic_iff_isometry.mpr fun _ hnc ↦ isometry_of_noncontractive_hilbertSphere hnc

/-- The unit sphere of any real inner product space $H$ (in particular, any real Hilbert space) is
plastic. -/
theorem isPlastic_hilbertSphere (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsPlastic (sphere (0 : H) 1) :=
  (isStronglyPlastic_hilbertSphere H).isPlastic

/-- Every bijective non-expansive self-map $F$ of the unit sphere of a real inner product space (in
particular, any real Hilbert space) is an `Isometry`. -/
theorem isometry_of_bijective_nonexpansive_hilbertSphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : sphere (0 : H) 1 → sphere (0 : H) 1}
    (hF : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) : Isometry F :=
  Isometry.of_dist_eq (isPlastic_iff.mp (isPlastic_hilbertSphere H) F hF hne)

end HilbertSphere

/-! ### Intended-Domain Non-Vacuity Witness on $\ell_2(\mathbb{N}, \mathbb{R})$ -/

section L2SphereWitness

private def l2SingleSphere (k : ℕ) : sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, lp.norm_single (by norm_num), norm_one]⟩

private lemma dist_l2SingleSphere_sq_of_ne {j k : ℕ} (hjk : j ≠ k) :
    dist (l2SingleSphere j) (l2SingleSphere k) ^ 2 = 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real]
  have hj : ‖(l2SingleSphere j : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (l2SingleSphere j).2
  have hk : ‖(l2SingleSphere k : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (l2SingleSphere k).2
  have hinner :
      inner ℝ (l2SingleSphere j : lp (fun _ : ℕ ↦ ℝ) 2) (l2SingleSphere k) = 0 := by
    change inner ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) = 0
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hjk, inner_zero_right]
  rw [hj, hk, hinner]
  norm_num

/-- The unit sphere of the complete infinite-dimensional real Hilbert space
$\ell_2(\mathbb{N}, \mathbb{R})$ is strongly plastic. -/
theorem isStronglyPlastic_l2Sphere :
    IsStronglyPlastic (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  isStronglyPlastic_hilbertSphere (lp (fun _ : ℕ ↦ ℝ) 2)

/-- The unit sphere of $\ell_2(\mathbb{N}, \mathbb{R})$ is not totally bounded, witnessing that
`isStronglyPlastic_hilbertSphere` applies strictly outside the totally bounded regime. -/
theorem not_totallyBounded_l2Sphere :
    ¬ TotallyBounded (Set.univ : Set (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)) := by
  intro htb
  obtain ⟨s, hsfin, hscov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by positivity)
  have hmem : ∀ z : sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, ∃ a ∈ s, z ∈ ball a (1 / 2) := fun z ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hscov (Set.mem_univ z)
  let c : ℕ → ↥s := fun n ↦
    ⟨Classical.choose (hmem (l2SingleSphere n)),
     (Classical.choose_spec (hmem (l2SingleSphere n))).1⟩
  have hc : ∀ n : ℕ, dist (l2SingleSphere n) (c n).1 < 1 / 2 := fun n ↦
    (Classical.choose_spec (hmem (l2SingleSphere n))).2
  have : Finite ↥s := hsfin
  obtain ⟨j, k, hjk, hcjk⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hcj : dist (l2SingleSphere j) (c k).1 < 1 / 2 := by
    rw [← congrArg Subtype.val hcjk]
    exact hc j
  have hck : dist (c k).1 (l2SingleSphere k) < 1 / 2 := by
    rw [dist_comm]
    exact hc k
  have hlt : dist (l2SingleSphere j) (l2SingleSphere k) < 1 := by
    linarith [dist_triangle (l2SingleSphere j) (c k).1 (l2SingleSphere k)]
  have hsq_lt : dist (l2SingleSphere j) (l2SingleSphere k) ^ 2 < 1 := by
    nlinarith [dist_nonneg (x := l2SingleSphere j) (y := l2SingleSphere k)]
  linarith [dist_l2SingleSphere_sq_of_ne hjk]

end L2SphereWitness

end Papers.arxiv_2605_06622
