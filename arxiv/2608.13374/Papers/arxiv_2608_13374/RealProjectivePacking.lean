module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Projective Metric, Orthogonal Measure, and Local Packing Entropy on Real Projective Space

This module equips `TauCeti.RealProjectiveSpace n` with its chordal projective metric
`projDist n [u] [v] = √(1 - ⟪u, v⟫²)`, constructs the isometric rank-one projection embedding
into `EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))` showing that `projDist n` metrizes the
quotient topology on `TauCeti.RealProjectiveSpace n`, defines the orthogonally invariant Borel
probability measure `realProjectiveMeasure n` pushed forward from the uniform sphere law,
identifies closed projective balls with Beta laws `betaMeasure (n / 2) (1 / 2)` on `[0, t²]`,
proves dimension-uniform polynomial upper and lower ball-volume bounds, and derives global and
local metric-entropy packing bounds on `TauCeti.RealProjectiveSpace (d - 1)` and on unit vectors
in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `projDist`: chordal projective distance `√(1 - ⟪u, v⟫²)` on
  `TauCeti.RealProjectiveSpace n`.
* `projEmbed`: scaled rank-one tensor isometric embedding of
  `TauCeti.RealProjectiveSpace n` into `EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))`.
* `instMetricSpace`,
  `instMeasurableSpace`,
  `instBorelSpace`: canonical metric and Borel measurable structures on
  `TauCeti.RealProjectiveSpace n` with `dist = projDist n` and quotient topology preserved
  definitionally.
* `realProjectiveMeasure`,
  `isProbabilityMeasure_realProjectiveMeasure`: orthogonally invariant
  probability measure on `TauCeti.RealProjectiveSpace n`.
* `realProjectiveMeasure_closedBall_eq_betaMeasure`,
  `ofReal_pow_le_realProjectiveMeasure_closedBall`,
  `realProjectiveMeasure_closedBall_le_ofReal_pow`: exact Beta
  representation and universal `(t / 2) ^ n` / `(√2 * t) ^ n` ball-volume bounds.
* `ofSphereFin`: projection from
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` to `TauCeti.RealProjectiveSpace (d - 1)` for
  `1 ≤ d`.
* `exists_realProjective_packing_explicit`,
  `exists_realProjective_packing`,
  `exists_sphere_projDist_packing_explicit`,
  `exists_sphere_projDist_packing`: `ε`-packings of
  `TauCeti.RealProjectiveSpace (d - 1)` and `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with
  matching global cardinality bounds and local ball-counting entropy bounds.

## Source correspondence (`arXiv:2608.13374v1`)

* `main_ams.tex`:
  * `\label{lem: packing}` (and `\label{eq: metric entrop}`, `\label{eq: local entropy}`):
    `projDist`, `realProjectiveMeasure`, `realProjectiveMeasure_closedBall_eq_betaMeasure`,
    `ofReal_pow_le_realProjectiveMeasure_closedBall`,
    `realProjectiveMeasure_closedBall_le_ofReal_pow`,
    `exists_realProjective_packing_explicit`, `exists_realProjective_packing`,
    `exists_sphere_projDist_packing_explicit`, `exists_sphere_projDist_packing`.

-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.RealProjectiveSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2608_13374

/-! ### 1. Chordal projective metric and rank-one isometric embedding -/

/-- The chordal projective distance `δ([u], [v]) = √(1 - ⟪u, v⟫²)` on
`TauCeti.RealProjectiveSpace n`, descended from the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def projDist (n : ℕ) (x y : RealProjectiveSpace n) : ℝ :=
  RealProjectiveSpace.lift n
    (fun u ↦ RealProjectiveSpace.lift n
      (fun v ↦ Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2))
      (fun v ↦ by simp))
    (fun u ↦ by
      ext z
      induction z using RealProjectiveSpace.inductionOn
      simp)
    x y

/-- Definitional unfolding of `projDist`. -/
theorem projDist_def (n : ℕ) (x y : RealProjectiveSpace n) :
    projDist n x y =
      RealProjectiveSpace.lift n
        (fun u ↦ RealProjectiveSpace.lift n
          (fun v ↦ Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
            (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2))
          (fun v ↦ by simp))
        (fun u ↦ by
          ext z
          induction z using RealProjectiveSpace.inductionOn
          simp)
        x y := by rw [projDist]

/-- Evaluating `projDist n` on antipodal classes `mk n u` and `mk n v` recovers `√(1 - ⟪u, v⟫²)`. -/
@[simp, grind =]
theorem projDist_mk (n : ℕ)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projDist n (mk n u) (mk n v) =
      Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) := by
  simp [projDist]

private lemma inner_sq_le_one_of_mem_sphere {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : sphere (0 : E) 1) :
    ⟪(u : E), (v : E)⟫_ℝ ^ 2 ≤ 1 := by
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hcs : |⟪(u : E), (v : E)⟫_ℝ| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm (u : E) (v : E)
  nlinarith [sq_abs ⟪(u : E), (v : E)⟫_ℝ, abs_nonneg ⟪(u : E), (v : E)⟫_ℝ]

/-- The squared projective distance between `[u]` and `[v]` equals `1 - ⟪u, v⟫²`. -/
theorem sq_projDist_mk (n : ℕ)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projDist n (mk n u) (mk n v) ^ 2 =
      1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2 := by
  rw [projDist_mk, Real.sq_sqrt]
  linarith [inner_sq_le_one_of_mem_sphere u v]

/-- Projective distance is nonnegative. -/
theorem projDist_nonneg (n : ℕ) (x y : RealProjectiveSpace n) :
    0 ≤ projDist n x y := by
  induction x using RealProjectiveSpace.inductionOn
  induction y using RealProjectiveSpace.inductionOn
  rw [projDist_mk]
  exact Real.sqrt_nonneg _

/-- Projective distance is bounded above by `1`. -/
theorem projDist_le_one (n : ℕ) (x y : RealProjectiveSpace n) :
    projDist n x y ≤ 1 := by
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  induction y using RealProjectiveSpace.inductionOn with | h v =>
  rw [projDist_mk]
  refine Real.sqrt_le_one.mpr ?_
  have hsq : 0 ≤ ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2 := sq_nonneg _
  linarith

/-- Projective distance from any projective point to itself is zero. -/
@[simp, grind =]
theorem projDist_self (n : ℕ) (x : RealProjectiveSpace n) :
    projDist n x x = 0 := by
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  have hu : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [projDist_mk, real_inner_self_eq_norm_sq, hu]
  norm_num

/-- Projective distance is symmetric. -/
theorem projDist_comm (n : ℕ) (x y : RealProjectiveSpace n) :
    projDist n x y = projDist n y x := by
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  induction y using RealProjectiveSpace.inductionOn with | h v =>
  rw [projDist_mk, projDist_mk, real_inner_comm]

/-- Scaled rank-one tensor map sending `[u]` on `TauCeti.RealProjectiveSpace n` to
`(1 / √2) • (u ⊗ u)` in `EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))`. -/
def projEmbed (n : ℕ) :
    RealProjectiveSpace n → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) :=
  RealProjectiveSpace.lift n
    (fun u ↦ (1 / Real.sqrt 2) •
      WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2))
    (fun u ↦ by
      congr 1
      ext p
      simp)

/-- Definitional unfolding of `projEmbed`. -/
theorem projEmbed_def (n : ℕ) (x : RealProjectiveSpace n) :
    projEmbed n x =
      RealProjectiveSpace.lift n
        (fun u ↦ (1 / Real.sqrt 2) •
          WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2))
        (fun u ↦ by
          congr 1
          ext p
          simp)
        x := by rw [projEmbed]

/-- Evaluating `projEmbed n` on `mk n u` gives `(1 / √2) • (u ⊗ u)`. -/
@[simp, grind =]
theorem projEmbed_mk (n : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projEmbed n (mk n u) =
      (1 / Real.sqrt 2) •
        WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2) := by
  simp [projEmbed]

/-- The rank-one tensor embedding `projEmbed n` is continuous on `TauCeti.RealProjectiveSpace n`. -/
@[fun_prop]
theorem continuous_projEmbed (n : ℕ) : Continuous (projEmbed n) := by
  rw [(isQuotientMap_mk n).continuous_iff]
  have hfun : projEmbed n ∘ mk n =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (1 / Real.sqrt 2) •
          WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2) := by
    ext u
    simp
  rw [hfun]
  have hval : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      WithLp.ofLp u.1) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp continuous_subtype_val
  have hmat : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℝ)).comp
      (continuous_pi fun p ↦
        ((continuous_apply p.1).comp hval).mul ((continuous_apply p.2).comp hval))
  exact hmat.const_smul (1 / Real.sqrt 2)

/-- The Euclidean distance between images under `projEmbed n` equals `projDist n`. -/
theorem dist_projEmbed_eq_projDist (n : ℕ) (x y : RealProjectiveSpace n) :
    dist (projEmbed n x) (projEmbed n y) = projDist n x y := by
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  induction y using RealProjectiveSpace.inductionOn with | h v =>
  rw [projEmbed_mk, projEmbed_mk, projDist_mk, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  set T : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) :=
    WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ u.1 p.1 * u.1 p.2) -
      WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) ↦ v.1 p.1 * v.1 p.2)
  have hu : ∑ i : Fin (n + 1), (u.1 i) ^ 2 = 1 := by
    have h1 : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 := EuclideanSpace.norm_sq_eq u.1
    simp only [Real.norm_eq_abs, sq_abs] at h2
    nlinarith
  have hv : ∑ i : Fin (n + 1), (v.1 i) ^ 2 = 1 := by
    have h1 : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have h2 := EuclideanSpace.norm_sq_eq v.1
    simp only [Real.norm_eq_abs, sq_abs] at h2
    nlinarith
  have huv : ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ = ∑ i : Fin (n + 1), u.1 i * v.1 i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hT_sq : ‖T‖ ^ 2 =
      2 * (1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [T, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type]
    have hexp : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (u.1 i * u.1 j - v.1 i * v.1 j) ^ 2 =
        (∑ i : Fin (n + 1), u.1 i ^ 2) * (∑ j : Fin (n + 1), u.1 j ^ 2) +
          (∑ i : Fin (n + 1), v.1 i ^ 2) * (∑ j : Fin (n + 1), v.1 j ^ 2) -
          2 * ((∑ i : Fin (n + 1), u.1 i * v.1 i) * (∑ j : Fin (n + 1), u.1 j * v.1 j)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp, hu, hv, huv]
    ring
  have hT_norm : ‖T‖ = Real.sqrt (2 * (1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2)) := by
    rw [← hT_sq, Real.sqrt_sq (norm_nonneg T)]
  rw [hT_norm, Real.sqrt_mul (by positivity)]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsqrt2]

/-- Projective distance vanishes if and only if the two projective points are equal. -/
theorem projDist_eq_zero_iff (n : ℕ) (x y : RealProjectiveSpace n) :
    projDist n x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ projDist_self n x⟩
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  induction y using RealProjectiveSpace.inductionOn with | h v =>
  have hsq : 1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2 = 0 := by
    have h0 := sq_projDist_mk n u v
    rw [h, zero_pow two_ne_zero] at h0
    exact h0.symm
  have h1 : ⟪(u : EuclideanSpace ℝ (Fin (n + 1))),
      (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2 = 1 := by linarith
  have hu : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [mk_eq_mk_iff]
  rcases sq_eq_one_iff.mp h1 with huv | huv
  · left
    apply Subtype.ext
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hns : ‖(u : EuclideanSpace ℝ (Fin (n + 1))) - v.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, huv]
      ring
    nlinarith [norm_nonneg ((u : EuclideanSpace ℝ (Fin (n + 1))) - v.1)]
  · right
    apply Subtype.ext
    change (u : EuclideanSpace ℝ (Fin (n + 1))) = -v.1
    rw [← add_eq_zero_iff_eq_neg, ← norm_eq_zero]
    have hns : ‖(u : EuclideanSpace ℝ (Fin (n + 1))) + v.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, huv]
      ring
    nlinarith [norm_nonneg ((u : EuclideanSpace ℝ (Fin (n + 1))) + v.1)]

/-- The rank-one tensor embedding `projEmbed n` is injective. -/
theorem projEmbed_injective (n : ℕ) : Function.Injective (projEmbed n) := by
  intro x y h
  rw [← projDist_eq_zero_iff n, ← dist_projEmbed_eq_projDist, h, dist_self]

/-- The rank-one tensor embedding `projEmbed n` is a closed topological embedding. -/
theorem isClosedEmbedding_projEmbed (n : ℕ) :
    Topology.IsClosedEmbedding (projEmbed n) :=
  (continuous_projEmbed n).isClosedEmbedding (projEmbed_injective n)

/-- Canonical metric space structure on `TauCeti.RealProjectiveSpace n` with distance
definitionally equal to `projDist n` and underlying topology definitionally equal to the quotient
topology `TauCeti.RealProjectiveSpace.instTopologicalSpace n`. -/
scoped instance instMetricSpace (n : ℕ) : MetricSpace (RealProjectiveSpace n) :=
  MetricSpace.ofDistTopology (projDist n) (projDist_self n) (projDist_comm n)
    (fun x y z ↦ by
      simp_rw [← dist_projEmbed_eq_projDist]
      exact dist_triangle _ _ _)
    (fun s ↦ by
      have hemb := (isClosedEmbedding_projEmbed n).isEmbedding
      rw [isOpen_iff_mem_nhds]
      refine forall₂_congr fun x _ ↦ ?_
      rw [hemb.isInducing.nhds_eq_comap, (Metric.nhds_basis_ball.comap _).mem_iff]
      refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
      simp only [subset_def, mem_preimage, Metric.mem_ball, dist_comm,
        dist_projEmbed_eq_projDist])
    (fun x y h ↦ (projDist_eq_zero_iff n x y).mp h)

/-- The metric distance on `TauCeti.RealProjectiveSpace n` is definitionally `projDist n`. -/
theorem dist_eq_projDist (n : ℕ) (x y : RealProjectiveSpace n) :
    dist x y = projDist n x y := by rfl

/-- The Borel measurable space on `TauCeti.RealProjectiveSpace n`. -/
scoped instance instMeasurableSpace (n : ℕ) : MeasurableSpace (RealProjectiveSpace n) :=
  borel (RealProjectiveSpace n)

/-- `TauCeti.RealProjectiveSpace n` is a Borel measurable space. -/
scoped instance instBorelSpace (n : ℕ) : BorelSpace (RealProjectiveSpace n) := ⟨rfl⟩

/-! ### 2. Orthogonally invariant probability measure and universal ball-volume bounds -/

/-- The orthogonally invariant Borel probability measure on `TauCeti.RealProjectiveSpace n`,
defined as the pushforward of the uniform sphere measure along the antipodal quotient map `mk n`. -/
def realProjectiveMeasure (n : ℕ) : Measure (RealProjectiveSpace n) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map (mk n)

/-- Definitional unfolding of `realProjectiveMeasure`. -/
theorem realProjectiveMeasure_def (n : ℕ) :
    realProjectiveMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map (mk n) := by
  rw [realProjectiveMeasure]

/-- `realProjectiveMeasure n` is a probability measure in every dimension `n : ℕ`. -/
instance isProbabilityMeasure_realProjectiveMeasure (n : ℕ) :
    IsProbabilityMeasure (realProjectiveMeasure n) where
  measure_univ := by
    rw [realProjectiveMeasure_def, Measure.map_apply (continuous_mk n).measurable .univ]
    simp

/-- An orthogonal transformation of `EuclideanSpace ℝ (Fin (n + 1))` descends to a map on
`TauCeti.RealProjectiveSpace n` preserving `realProjectiveMeasure n`. -/
theorem map_linearIsometryEquiv_realProjectiveMeasure (n : ℕ)
    (U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (realProjectiveMeasure n).map
        (RealProjectiveSpace.lift n
          (fun u ↦ mk n ⟨U u.1, by simp⟩)
          (fun u ↦ by
            have hneg : (⟨U (-u).1, by simp⟩ :
                sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = -⟨U u.1, by simp⟩ := by
              ext
              simp
            rw [hneg, mk_neg])) =
      realProjectiveMeasure n := by
  let f : RealProjectiveSpace n → RealProjectiveSpace n :=
    RealProjectiveSpace.lift n
      (fun u ↦ mk n ⟨U u.1, by simp⟩)
      (fun u ↦ by
        have hneg : (⟨U (-u).1, by simp⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = -⟨U u.1, by simp⟩ := by
          ext
          simp
        rw [hneg, mk_neg])
  let g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hcomp : f ∘ mk n = mk n ∘ g := by
    ext u
    exact RealProjectiveSpace.lift_mk n _ _ u
  have hf_cont : Continuous f := by
    rw [(isQuotientMap_mk n).continuous_iff, hcomp]
    exact (continuous_mk n).comp (U.continuous.subtype_map _)
  rw [realProjectiveMeasure_def, Measure.map_map hf_cont.measurable (continuous_mk n).measurable,
    hcomp, ← Measure.map_map (continuous_mk n).measurable (U.continuous.measurable.subtype_map _),
    U.map_uniformSphereMeasure]

/-- For `1 ≤ n`, every closed `projDist`-ball of radius `t ≥ 0` in `TauCeti.RealProjectiveSpace n`
has `realProjectiveMeasure n` equal to `betaMeasure (n / 2) (1 / 2) (Set.Iic (t ^ 2))`. -/
theorem realProjectiveMeasure_closedBall_eq_betaMeasure {n : ℕ} (hn : 1 ≤ n)
    (x : RealProjectiveSpace n) {t : ℝ} (ht : 0 ≤ t) :
    realProjectiveMeasure n {y | projDist n y x ≤ t} =
      betaMeasure ((n : ℝ) / 2) (1 / 2) (Set.Iic (t ^ 2)) := by
  induction x using RealProjectiveSpace.inductionOn with | h u =>
  have hmeas_ball : MeasurableSet {y : RealProjectiveSpace n | projDist n y (mk n u) ≤ t} :=
    measurableSet_closedBall
  rw [realProjectiveMeasure_def, Measure.map_apply (continuous_mk n).measurable hmeas_ball]
  have hpre : mk n ⁻¹' {y : RealProjectiveSpace n | projDist n y (mk n u) ≤ t} =
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) ⁻¹'
        Set.Iic (t ^ 2) := by
    ext v
    simp only [mem_preimage, Set.mem_ofPred_eq, projDist_mk, mem_Iic, real_inner_comm]
    exact Real.sqrt_le_left ht
  rw [hpre]
  have hfinrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq_law : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) =
      betaMeasure (1 / 2) ((n : ℝ) / 2) := by
    have hmap := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hfinrank
      (u : EuclideanSpace ℝ (Fin (n + 1)))
    rw [finrank_euclideanSpace_fin, hu_norm] at hmap
    have hsub : (((n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) / 2 := by push_cast; ring
    have hid : (fun s : ℝ ↦ (1 : ℝ) ^ 2 * s) = id := by ext s; simp
    simpa [hsub, hid] using hmap
  have h1sub_law : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) =
      betaMeasure ((n : ℝ) / 2) (1 / 2) := by
    have hcomp : (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        1 - ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) =
        (fun s : ℝ ↦ 1 - s) ∘
          (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) :=
      rfl
    have hmeas_sq : Measurable (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ ^ 2) :=
      ((continuous_const.inner continuous_subtype_val).pow 2).measurable
    rw [hcomp, ← Measure.map_map (by fun_prop) hmeas_sq, hsq_law,
      TauCeti.Probability.betaMeasure_map_one_sub]
  rw [← Measure.map_apply _ measurableSet_Iic, h1sub_law]
  exact (continuous_const.sub
    ((continuous_const.inner continuous_subtype_val).pow 2)).measurable

private def betaBallCoeff (n : ℕ) : ℝ :=
  2 / ((n : ℝ) * beta ((n : ℝ) / 2) (1 / 2))

private lemma betaBallCoeff_one : betaBallCoeff 1 = 2 / Real.pi := by
  have hb : beta ((1 : ℝ) / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    rw [hsq]
    norm_num [Real.Gamma_one]
  rw [betaBallCoeff, Nat.cast_one, one_mul, hb]

private lemma betaBallCoeff_two : betaBallCoeff 2 = 1 / 2 := by
  have hb : beta ((2 : ℝ) / 2) (1 / 2) = 2 := by
    norm_num [ProbabilityTheory.beta_one_left]
  norm_num [betaBallCoeff, hb]

private lemma betaBallCoeff_add_two {n : ℕ} (hn : 1 ≤ n) :
    betaBallCoeff (n + 2) = (((n : ℝ) + 1) / ((n : ℝ) + 2)) * betaBallCoeff n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have harg : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have hb := ProbabilityTheory.beta_add_one_left (a := (n : ℝ) / 2) (b := 1 / 2)
    (by positivity) (by positivity)
  have hb_pos : 0 < beta ((n : ℝ) / 2) (1 / 2) :=
    beta_pos (by positivity) (by positivity)
  simp only [betaBallCoeff, harg, hb]
  push_cast
  field_simp [hn_pos.ne', hb_pos.ne']

private lemma betaBallCoeff_bounds :
    ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ^ n ≤ betaBallCoeff n ∧ betaBallCoeff n ≤ 1
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
      rw [betaBallCoeff_one]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      constructor
      · rw [pow_one, div_le_div_iff₀ two_pos Real.pi_pos]
        linarith
      · rw [div_le_one Real.pi_pos]
        linarith
  | 2, _ => by
      rw [betaBallCoeff_two]
      norm_num
  | n + 3, _ => by
      have ih := betaBallCoeff_bounds (n + 1) (by omega)
      have hrec := betaBallCoeff_add_two (n := n + 1) (by omega)
      rw [show n + 1 + 2 = n + 3 by omega] at hrec
      rw [hrec]
      have hfac_lo : (1 / 2 : ℝ) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2) := by
        rw [show (1 / 2 : ℝ) ^ 2 = (1 : ℝ) / 4 by norm_num,
          div_le_div_iff₀ (by norm_num) (by positivity)]
        push_cast
        linarith
      have hfac_hi : (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        push_cast
        linarith
      have hc_nonneg : 0 ≤ betaBallCoeff (n + 1) :=
        le_trans (by positivity) ih.1
      constructor
      · calc (1 / 2 : ℝ) ^ (n + 3)
            = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
          _ ≤ (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2) * betaBallCoeff (n + 1) :=
            mul_le_mul hfac_lo ih.1 (by positivity) (by positivity)
      · calc (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2) * betaBallCoeff (n + 1)
            ≤ 1 * 1 := mul_le_mul hfac_hi ih.2 hc_nonneg zero_le_one
          _ = 1 := one_mul 1

private lemma lintegral_rpow_Ioo_sq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2),
        ENNReal.ofReal ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)) =
      ENNReal.ofReal (betaBallCoeff n * t ^ n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hb_pos : 0 < beta ((n : ℝ) / 2) (1 / 2) := beta_pos (by positivity) (by positivity)
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ ((n : ℝ) / 2 - 1)) volume 0 (t ^ 2) := by
    apply intervalIntegral.intervalIntegrable_rpow'
    linarith
  have hint_c : IntegrableOn
      (fun y : ℝ ↦ (1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1))
      (Set.Ioo 0 (t ^ 2)) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact hint.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_c]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ t ^ 2),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ ((n : ℝ) / 2 - 1 + 1) = 0 := by
      rw [sub_add_cancel, Real.zero_rpow (by positivity)]
    have ht_pow : (t ^ 2) ^ ((n : ℝ) / 2 - 1 + 1) = t ^ n := by
      rw [sub_add_cancel, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      push_cast
      rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
    rw [h0, ht_pow, sub_zero, sub_add_cancel]
    simp only [betaBallCoeff]
    field_simp [hn_pos.ne', hb_pos.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)

/-- **Universal lower bound on projective ball volume**: for every `n ≥ 1`, center
`x : TauCeti.RealProjectiveSpace n`, and radius `0 < t ≤ 1`, the closed `projDist`-ball of radius
`t` around `x` has `realProjectiveMeasure n` at least `(t / 2) ^ n`. -/
theorem ofReal_pow_le_realProjectiveMeasure_closedBall {n : ℕ} (hn : 1 ≤ n)
    (x : RealProjectiveSpace n) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    ENNReal.ofReal ((t / 2) ^ n) ≤ realProjectiveMeasure n {y | projDist n y x ≤ t} := by
  rw [realProjectiveMeasure_closedBall_eq_betaMeasure hn x ht₀.le]
  have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith
  have hsub : Set.Ioo (0 : ℝ) (t ^ 2) ⊆ Set.Iic (t ^ 2) := fun _ hy ↦ hy.2.le
  have hlo_coeff : (t / 2) ^ n ≤ betaBallCoeff n * t ^ n := by
    have hsplit_pow : (t / 2) ^ n = (1 / 2 : ℝ) ^ n * t ^ n := by
      rw [← mul_pow]
      ring_nf
    rw [hsplit_pow]
    exact mul_le_mul_of_nonneg_right (betaBallCoeff_bounds n hn).1 (by positivity)
  calc ENNReal.ofReal ((t / 2) ^ n)
      ≤ ENNReal.ofReal (betaBallCoeff n * t ^ n) := ENNReal.ofReal_le_ofReal hlo_coeff
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2),
          ENNReal.ofReal ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)) :=
        (lintegral_rpow_Ioo_sq hn ht₀).symm
    _ ≤ ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2), betaPDF ((n : ℝ) / 2) (1 / 2) y := by
        refine setLIntegral_mono (measurable_betaPDFReal _ _).ennreal_ofReal fun y hy ↦ ?_
        rw [betaPDF_of_pos_lt_one hy.1 (hy.2.trans_le ht_sq_le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1y : 1 ≤ (1 - y) ^ ((1 : ℝ) / 2 - 1) := by
          have hpos : 0 < 1 - y := by linarith [hy.2]
          have hle1 : 1 - y ≤ 1 := by linarith [hy.1]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1 (by norm_num)
        have hbase_nonneg :
            0 ≤ (1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1) := by
          have hb_pos : 0 < beta ((n : ℝ) / 2) (1 / 2) :=
            beta_pos (by positivity) (by positivity)
          exact mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
        exact le_mul_of_one_le_right hbase_nonneg h1y
    _ ≤ ∫⁻ y in Set.Iic (t ^ 2), betaPDF ((n : ℝ) / 2) (1 / 2) y :=
        lintegral_mono_set hsub
    _ = betaMeasure ((n : ℝ) / 2) (1 / 2) (Set.Iic (t ^ 2)) :=
        (withDensity_apply _ measurableSet_Iic).symm

/-- **Universal upper bound on projective ball volume**: for every `n ≥ 1`, center
`x : TauCeti.RealProjectiveSpace n`, and radius `0 < t`, the closed `projDist`-ball of radius `t`
around `x` has `realProjectiveMeasure n` at most `(√2 * t) ^ n`. -/
theorem realProjectiveMeasure_closedBall_le_ofReal_pow {n : ℕ} (hn : 1 ≤ n)
    (x : RealProjectiveSpace n) {t : ℝ} (ht₀ : 0 < t) :
    realProjectiveMeasure n {y | projDist n y x ≤ t} ≤
      ENNReal.ofReal ((Real.sqrt 2 * t) ^ n) := by
  by_cases ht_large : 1 ≤ Real.sqrt 2 * t
  · calc realProjectiveMeasure n {y | projDist n y x ≤ t}
        ≤ realProjectiveMeasure n Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((Real.sqrt 2 * t) ^ n) :=
          ENNReal.ofReal_le_ofReal (one_le_pow₀ ht_large)
  · push Not at ht_large
    rw [realProjectiveMeasure_closedBall_eq_betaMeasure hn x ht₀.le,
      betaMeasure, withDensity_apply _ measurableSet_Iic]
    have ht_sq_half : t ^ 2 < 1 / 2 := by
      have hsq : (Real.sqrt 2 * t) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ ht_large (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt two_pos.le] at hsq
      linarith
    have hsplit : ∫⁻ y in Set.Iic (t ^ 2), betaPDF ((n : ℝ) / 2) (1 / 2) y =
        ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2), betaPDF ((n : ℝ) / 2) (1 / 2) y := by
      have hunion1 : Set.Iic (t ^ 2) = Set.Iic 0 ∪ Set.Ioc 0 (t ^ 2) :=
        (Iic_union_Ioc_eq_Iic (by positivity)).symm
      have hdisj1 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (t ^ 2)) :=
        Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.not_gt hz2.1
      have hunion2 : Set.Ioc (0 : ℝ) (t ^ 2) = Set.Ioo 0 (t ^ 2) ∪ {t ^ 2} := by
        ext z
        simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨hz1, hz2⟩
          rcases lt_or_eq_of_le hz2 with hlt | rfl
          · exact Or.inl ⟨hz1, hlt⟩
          · exact Or.inr rfl
        · rintro (⟨hz1, hz2⟩ | rfl)
          · exact ⟨hz1, hz2.le⟩
          · exact ⟨by positivity, le_rfl⟩
      have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (t ^ 2)) {t ^ 2} :=
        Set.disjoint_singleton_right.mpr fun hz ↦ hz.2.ne rfl
      rw [hunion1, lintegral_union measurableSet_Ioc hdisj1,
        setLIntegral_eq_zero measurableSet_Iic fun y hy ↦ betaPDF_eq_zero_of_nonpos hy,
        zero_add, hunion2, lintegral_union (measurableSet_singleton _) hdisj2,
        setLIntegral_measure_zero _ _ (measure_singleton _), add_zero]
    rw [hsplit]
    calc ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2), betaPDF ((n : ℝ) / 2) (1 / 2) y
        ≤ ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2),
            ENNReal.ofReal (Real.sqrt 2 *
              ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1))) := by
          refine setLIntegral_mono (by fun_prop) fun y hy ↦ ?_
          rw [betaPDF_of_pos_lt_one hy.1 (by linarith [hy.2])]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1y_ge : (1 : ℝ) / 2 ≤ 1 - y := by linarith [hy.2]
          have hrpow_le : (1 - y) ^ ((1 : ℝ) / 2 - 1) ≤ Real.sqrt 2 := by
            have h1 : (1 - y) ^ ((1 : ℝ) / 2 - 1) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2 - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1y_ge (by norm_num)
            have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2 - 1) = Real.sqrt 2 := by
              rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num,
                Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
                Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
            exact h1.trans_eq h2
          have hbase_nonneg :
              0 ≤ (1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1) := by
            have hb_pos : 0 < beta ((n : ℝ) / 2) (1 / 2) :=
              beta_pos (by positivity) (by positivity)
            exact mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
          calc (1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1) *
                (1 - y) ^ ((1 : ℝ) / 2 - 1)
              ≤ (1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1) * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_left hrpow_le hbase_nonneg
            _ = Real.sqrt 2 * ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)) :=
                mul_comm _ _
      _ = ENNReal.ofReal (Real.sqrt 2) *
            ∫⁻ y in Set.Ioo (0 : ℝ) (t ^ 2),
              ENNReal.ofReal ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)) := by
          have hmul : (fun y : ℝ ↦ ENNReal.ofReal (Real.sqrt 2 *
              ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)))) =
              fun y : ℝ ↦ ENNReal.ofReal (Real.sqrt 2) *
                ENNReal.ofReal ((1 / beta ((n : ℝ) / 2) (1 / 2)) * y ^ ((n : ℝ) / 2 - 1)) := by
            ext y
            exact ENNReal.ofReal_mul (by positivity)
          rw [hmul, lintegral_const_mul _ (by fun_prop)]
      _ = ENNReal.ofReal (Real.sqrt 2 * (betaBallCoeff n * t ^ n)) := by
          rw [lintegral_rpow_Ioo_sq hn ht₀, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((Real.sqrt 2 * t) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt zero_le_one two_pos.le]
            norm_num
          have hpow_sqrt : Real.sqrt 2 ≤ (Real.sqrt 2) ^ n := by
            simpa using pow_le_pow_right₀ hsqrt2_ge1 hn
          have hcoeff_le : betaBallCoeff n * t ^ n ≤ t ^ n := by
            simpa using mul_le_mul_of_nonneg_right (betaBallCoeff_bounds n hn).2 (by positivity)
          have hcoeff_nonneg : 0 ≤ betaBallCoeff n * t ^ n :=
            mul_nonneg (le_trans (by positivity) (betaBallCoeff_bounds n hn).1) (by positivity)
          calc Real.sqrt 2 * (betaBallCoeff n * t ^ n)
              ≤ (Real.sqrt 2) ^ n * t ^ n :=
                mul_le_mul hpow_sqrt hcoeff_le hcoeff_nonneg (by positivity)
            _ = (Real.sqrt 2 * t) ^ n := (mul_pow _ _ _).symm

/-! ### 3. Bridge from unit spheres in `ℝ^d` to `RealProjectiveSpace (d - 1)` -/

/-- Canonical antipodal projection from the unit sphere of `EuclideanSpace ℝ (Fin d)` (for `1 ≤ d`)
onto `TauCeti.RealProjectiveSpace (d - 1)`, transporting coordinates along
`Fin d ≃ Fin (d - 1 + 1)`. -/
def ofSphereFin {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : RealProjectiveSpace (d - 1) :=
  mk (d - 1)
    ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd).symm) u.1,
      by simp⟩

/-- Definitional unfolding of `ofSphereFin`. -/
theorem ofSphereFin_def {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ofSphereFin hd u =
      mk (d - 1)
        ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd).symm) u.1,
          by simp⟩ := by rw [ofSphereFin]

/-- Every point of `TauCeti.RealProjectiveSpace (d - 1)` lifts to a unit vector in
`EuclideanSpace ℝ (Fin d)` when `1 ≤ d`. -/
theorem ofSphereFin_surjective {d : ℕ} (hd : 1 ≤ d) :
    Function.Surjective (ofSphereFin hd) := by
  intro x
  obtain ⟨w, rfl⟩ := mk_surjective (d - 1) x
  let φ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd).symm)
  refine ⟨⟨φ.symm w.1, by simp⟩, ?_⟩
  rw [ofSphereFin]
  exact congrArg (mk (d - 1)) (Subtype.ext (φ.apply_symm_apply w.1))

/-- Antipodal unit vectors in `EuclideanSpace ℝ (Fin d)` map to the same projective point under
`ofSphereFin`. -/
@[simp, grind =]
theorem ofSphereFin_neg {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ofSphereFin hd (-u) = ofSphereFin hd u := by
  let φ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd).symm)
  have hneg : (⟨φ (-u).1, by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin (d - 1 + 1))) 1) = -⟨φ u.1, by simp⟩ := by
    ext
    simp [φ]
  rw [ofSphereFin, ofSphereFin, hneg, mk_neg]

/-- Two unit vectors in `EuclideanSpace ℝ (Fin d)` have the same image under `ofSphereFin` if and
only if they are equal or antipodal. -/
@[simp, grind =]
theorem ofSphereFin_eq_iff {d : ℕ} (hd : 1 ≤ d)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ofSphereFin hd u = ofSphereFin hd v ↔ u = v ∨ u = -v := by
  let φ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd).symm)
  rw [ofSphereFin, ofSphereFin, mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · left
      apply Subtype.ext
      exact φ.injective (congrArg Subtype.val h)
    · right
      apply Subtype.ext
      have hv : φ u.1 = -φ v.1 := congrArg Subtype.val h
      rw [← map_neg] at hv
      exact φ.injective hv
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      ext
      simp

/-- Projective distance between `ofSphereFin hd u` and `ofSphereFin hd v` equals
`√(1 - ⟪u, v⟫²)`. -/
@[simp, grind =]
theorem projDist_ofSphereFin {d : ℕ} (hd : 1 ≤ d)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    projDist (d - 1) (ofSphereFin hd u) (ofSphereFin hd v) =
      Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
  rw [ofSphereFin, ofSphereFin, projDist_mk]
  congr 2
  rw [LinearIsometryEquiv.inner_map_map]

/-! ### 4. Global and local metric entropy packing bounds on `RP^{d - 1}` and `S^{d - 1}` -/

/-- **Explicit-constant projective packing and local metric entropy**: for every dimension `d ≥ 2`
and scale `0 < ε < 1`, there exists an `ε`-packing `U` of `TauCeti.RealProjectiveSpace (d - 1)`
satisfying `((1 / 2) / ε) ^ (d - 1) ≤ U.card ≤ (4 / ε) ^ (d - 1)` and, for every projective point
`v` and radius `R ≥ ε`, `|(U ∩ B_δ(v, R))| ≤ (12 * R / ε) ^ (d - 1)`. -/
theorem exists_realProjective_packing_explicit {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ U : Finset (RealProjectiveSpace (d - 1)),
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ε < projDist (d - 1) x y) ∧
      (((1 / 2 : ℝ) / ε) ^ (d - 1) ≤ (U.card : ℝ) ∧
        (U.card : ℝ) ≤ (4 / ε) ^ (d - 1)) ∧
      (∀ (v : RealProjectiveSpace (d - 1)) {R : ℝ}, ε ≤ R →
        ((U.filter fun x ↦ projDist (d - 1) x v ≤ R).card : ℝ) ≤
          (12 * R / ε) ^ (d - 1)) := by
  set n : ℕ := d - 1
  have hn : 1 ≤ n := by omega
  let εnn : ℝ≥0 := ⟨ε, hε₀.le⟩
  have hε_half_pos : 0 < ε / 2 := by linarith
  have hε_half_le : ε / 2 ≤ 1 := by linarith
  have hm_ball : ∀ x ∈ (Set.univ : Set (RealProjectiveSpace n)),
      ENNReal.ofReal ((ε / 4) ^ n) ≤
        realProjectiveMeasure n (closedBall x (εnn / 2)) := by
    intro x _
    have hdiv : (ε / 2) / 2 = ε / 4 := by ring
    change ENNReal.ofReal ((ε / 4) ^ n) ≤
      realProjectiveMeasure n {y | projDist n y x ≤ ε / 2}
    rw [← hdiv]
    exact ofReal_pow_le_realProjectiveMeasure_closedBall hn x hε_half_pos hε_half_le
  have hm_pos : 0 < (ε / 4) ^ n := by positivity
  have hm_ne_zero : ENNReal.ofReal ((ε / 4) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
  have hμ_fin :
      realProjectiveMeasure n (cthickening (εnn / 2) (Set.univ : Set (RealProjectiveSpace n))) ≠
        ∞ := measure_ne_top _ _
  have hpack_ne_top : packingNumber εnn (Set.univ : Set (RealProjectiveSpace n)) ≠ ⊤ := by
    intro htop
    have h := TauCeti.packingNumber_mul_le_measure_cthickening hm_ball
    rw [htop, ENat.toENNReal_top, ENNReal.top_mul hm_ne_zero, top_le_iff] at h
    exact hμ_fin h
  have hS_fin : (maximalSeparatedSet εnn (Set.univ : Set (RealProjectiveSpace n))).Finite := by
    rw [← Set.encard_ne_top_iff, encard_maximalSeparatedSet hpack_ne_top]
    exact hpack_ne_top
  let U : Finset (RealProjectiveSpace n) := hS_fin.toFinset
  have hU_sep : IsSeparated εnn (U : Set (RealProjectiveSpace n)) := by
    simpa [U] using (isSeparated_maximalSeparatedSet (ε := εnn)
      (A := (Set.univ : Set (RealProjectiveSpace n))))
  have hU_cov : IsCover εnn (Set.univ : Set (RealProjectiveSpace n))
      (U : Set (RealProjectiveSpace n)) := by
    simpa [U] using isCover_maximalSeparatedSet hpack_ne_top
  refine ⟨U, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have hed : (εnn : ℝ≥0∞) < edist x y := hU_sep hx hy hxy
    rw [edist_dist, ENNReal.coe_lt_ofReal] at hed
    exact hed
  · -- Lower cardinality bound from `IsCover` and upper ball-volume bound
    have huniv_sub : (Set.univ : Set (RealProjectiveSpace n)) ⊆
        ⋃ x ∈ U, closedBall x ε := by
      intro y hy
      obtain ⟨x, hxU, hxy⟩ := hU_cov hy
      refine mem_biUnion hxU ?_
      rw [mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hε₀.le, ← edist_dist,
        ENNReal.ofReal_eq_coe_nnreal hε₀.le]
      exact hxy
    have h1_le : (1 : ℝ≥0∞) ≤
        (U.card : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt 2 * ε) ^ n) := by
      calc (1 : ℝ≥0∞)
          = realProjectiveMeasure n Set.univ := measure_univ.symm
        _ ≤ realProjectiveMeasure n (⋃ x ∈ U, closedBall x ε) := measure_mono huniv_sub
        _ ≤ ∑ x ∈ U, realProjectiveMeasure n (closedBall x ε) :=
            measure_biUnion_finset_le U (fun x ↦ closedBall x ε)
        _ ≤ ∑ _x ∈ U, ENNReal.ofReal ((Real.sqrt 2 * ε) ^ n) :=
            Finset.sum_le_sum fun x _ ↦ realProjectiveMeasure_closedBall_le_ofReal_pow hn x hε₀
        _ = (U.card : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt 2 * ε) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hreal : 1 ≤ (U.card : ℝ) * (Real.sqrt 2 * ε) ^ n := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Nat.cast_nonneg _) (by positivity))] at h1_le
      exact h1_le
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hpow_le : (Real.sqrt 2 * ε) ^ n ≤ (2 * ε) ^ n :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hsqrt2_le2 hε₀.le) n
    have h1_le2 : 1 ≤ (U.card : ℝ) * (2 * ε) ^ n :=
      hreal.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc (1 / 2 : ℝ) ^ n
        ≤ ((U.card : ℝ) * (2 * ε) ^ n) * (1 / 2 : ℝ) ^ n :=
          le_mul_of_one_le_left (by positivity) h1_le2
      _ = (U.card : ℝ) * ε ^ n := by
          rw [mul_assoc, ← mul_pow]
          congr 1
          ring_nf
  · -- Upper cardinality bound from disjoint half-balls
    have hcard_mul : (U.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 4) ^ n) ≤ 1 := by
      calc (U.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 4) ^ n)
          ≤ realProjectiveMeasure n (cthickening (εnn / 2) Set.univ) :=
            hU_sep.card_mul_le_measure_cthickening (subset_univ _) fun x _ ↦ hm_ball x trivial
        _ ≤ realProjectiveMeasure n Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hreal : (U.card : ℝ) * (ε / 4) ^ n ≤ 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hcard_mul
      exact hcard_mul
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc (U.card : ℝ) * ε ^ n
        = ((U.card : ℝ) * (ε / 4) ^ n) * 4 ^ n := by
          rw [mul_assoc, ← mul_pow]
          congr 1
          ring_nf
      _ ≤ 1 * 4 ^ n := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = 4 ^ n := one_mul _
  · -- Local entropy bound at arbitrary center `v` and scale `R ≥ ε`
    intro v R hR
    let Uv := U.filter fun x ↦ projDist n x v ≤ R
    have hUv_sep : IsSeparated εnn (Uv : Set (RealProjectiveSpace n)) :=
      hU_sep.subset (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    have hdisj : (Uv : Set (RealProjectiveSpace n)).PairwiseDisjoint
        (fun x ↦ closedBall x (εnn / 2)) :=
      hUv_sep.pairwiseDisjoint_closedBall
    have hsub_ball : (⋃ x ∈ Uv, closedBall x (εnn / 2)) ⊆ closedBall v (R + ε / 2) := by
      intro z hz
      simp only [mem_iUnion, mem_closedBall] at hz ⊢
      obtain ⟨x, hxUv, hzx⟩ := hz
      have hxv : dist x v ≤ R := (Finset.mem_filter.mp hxUv).2
      have hzx' : dist z x ≤ ε / 2 := hzx
      calc dist z v ≤ dist z x + dist x v := dist_triangle z x v
        _ ≤ ε / 2 + R := add_le_add hzx' hxv
        _ = R + ε / 2 := add_comm _ _
    have hR_pos : 0 < R + ε / 2 := by linarith
    have hvol : (Uv.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 4) ^ n) ≤
        ENNReal.ofReal ((Real.sqrt 2 * (R + ε / 2)) ^ n) := by
      calc (Uv.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 4) ^ n)
          = ∑ _x ∈ Uv, ENNReal.ofReal ((ε / 4) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Uv, realProjectiveMeasure n (closedBall x (εnn / 2)) :=
            Finset.sum_le_sum fun x _ ↦ hm_ball x trivial
        _ = realProjectiveMeasure n (⋃ x ∈ Uv, closedBall x (εnn / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
        _ ≤ realProjectiveMeasure n (closedBall v (R + ε / 2)) := measure_mono hsub_ball
        _ ≤ ENNReal.ofReal ((Real.sqrt 2 * (R + ε / 2)) ^ n) :=
            realProjectiveMeasure_closedBall_le_ofReal_pow hn v hR_pos
    have hreal : (Uv.card : ℝ) * (ε / 4) ^ n ≤ (Real.sqrt 2 * (R + ε / 2)) ^ n := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
      exact hvol
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hbase_le : Real.sqrt 2 * (R + ε / 2) ≤ 3 * R := by
      have hRe : R + ε / 2 ≤ (3 / 2) * R := by linarith
      calc Real.sqrt 2 * (R + ε / 2)
          ≤ 2 * ((3 / 2) * R) := mul_le_mul hsqrt2_le2 hRe (by positivity) two_pos.le
        _ = 3 * R := by ring
    have hpow_le : (Real.sqrt 2 * (R + ε / 2)) ^ n ≤ (3 * R) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase_le n
    have hreal2 : (Uv.card : ℝ) * (ε / 4) ^ n ≤ (3 * R) ^ n := hreal.trans hpow_le
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc (Uv.card : ℝ) * ε ^ n
        = ((Uv.card : ℝ) * (ε / 4) ^ n) * 4 ^ n := by
          rw [mul_assoc, ← mul_pow]
          congr 1
          ring_nf
      _ ≤ (3 * R) ^ n * 4 ^ n := mul_le_mul_of_nonneg_right hreal2 (by positivity)
      _ = (12 * R) ^ n := by
          rw [← mul_pow]
          congr 1
          ring

/-- **Local metric entropy bounds for `(RP^{d - 1}, δ)`**: there exist universal constants
`c > 0`, `C > 0`, and `ctilde > 0` such that for every dimension `d ≥ 2` and every `0 < ε < 1`,
`TauCeti.RealProjectiveSpace (d - 1)` admits a finite `ε`-packing `U` satisfying
`(c / ε) ^ (d - 1) ≤ U.card ≤ (C / ε) ^ (d - 1)` and, for every projective point `v` and radius
`R ≥ ε`, `|(U ∩ B_δ(v, R))| ≤ (ctilde * R / ε) ^ (d - 1)`. -/
theorem exists_realProjective_packing :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ctilde > (0 : ℝ),
      ∀ ⦃d : ℕ⦄, 2 ≤ d → ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
        ∃ U : Finset (RealProjectiveSpace (d - 1)),
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ε < projDist (d - 1) x y) ∧
          ((c / ε) ^ (d - 1) ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ (C / ε) ^ (d - 1)) ∧
          (∀ (v : RealProjectiveSpace (d - 1)) {R : ℝ}, ε ≤ R →
            ((U.filter fun x ↦ projDist (d - 1) x v ≤ R).card : ℝ) ≤
              (ctilde * R / ε) ^ (d - 1)) :=
  ⟨1 / 2, by positivity, 4, by positivity, 12, by positivity,
    fun {_} hd {_} hε₀ hε₁ ↦ exists_realProjective_packing_explicit hd hε₀ hε₁⟩

/-- **Explicit-constant unit-sphere projective packing**: for every `d ≥ 2` and `0 < ε < 1`, there
exists a family
`u : Fin ⌊((1 / 2) / ε) ^ (d - 1)⌋₊ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
of unit vectors whose projective classes in `TauCeti.RealProjectiveSpace (d - 1)` are pairwise more
than `ε` apart (hence `u i ≠ ± u j` for `i ≠ j`) and satisfy the local entropy bound
`|{i | √(1 - ⟪u i, θ⟫²) ≤ R}| ≤ (12 * R / ε) ^ (d - 1)` for every `θ` on the unit sphere and
`R ≥ ε`. -/
theorem exists_sphere_projDist_packing_explicit {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ u : Fin ⌊((1 / 2 : ℝ) / ε) ^ (d - 1)⌋₊ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∀ i j, i ≠ j →
        ε < projDist (d - 1) (ofSphereFin (by omega) (u i)) (ofSphereFin (by omega) (u j))) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) ∧
      (∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {R : ℝ}, ε ≤ R →
        ((Finset.univ.filter fun i ↦
          Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
            (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R).card : ℝ) ≤
          (12 * R / ε) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨U, hsep, ⟨hlo, _⟩, hloc⟩ := exists_realProjective_packing_explicit hd hε₀ hε₁
  set m : ℕ := ⌊((1 / 2 : ℝ) / ε) ^ (d - 1)⌋₊
  have hm_le : m ≤ U.card := Nat.floor_le_of_le hlo
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hm_le
  let e : Fin m ≃ U' := (U'.equivFinOfCardEq hU'card).symm
  let u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun i ↦ Classical.choose (ofSphereFin_surjective hd1 (e i).1)
  have hu_proj : ∀ i : Fin m, ofSphereFin hd1 (u i) = (e i).1 :=
    fun i ↦ Classical.choose_spec (ofSphereFin_surjective hd1 (e i).1)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hu_proj i, hu_proj j]
    refine hsep (e i).1 (hU'sub (e i).2) (e j).1 (hU'sub (e j).2) ?_
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro i j hij
    have hne : ofSphereFin hd1 (u i) ≠ ofSphereFin hd1 (u j) := by
      rw [hu_proj i, hu_proj j]
      intro heq
      exact hij (e.injective (Subtype.ext heq))
    rw [ne_eq, ofSphereFin_eq_iff, not_or] at hne
    exact hne
  · intro θ R hR
    let S := Finset.univ.filter fun i : Fin m ↦
      Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
        (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R
    let T := U.filter fun x ↦ projDist (d - 1) x (ofSphereFin hd1 θ) ≤ R
    have hcard_le : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ (e i).1) ?_ ?_
      · intro i hi
        have hiR : Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
            (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R := (Finset.mem_filter.mp hi).2
        rw [← projDist_ofSphereFin hd1 (u i) θ, hu_proj i] at hiR
        exact Finset.mem_filter.mpr ⟨hU'sub (e i).2, hiR⟩
      · intro i _ j _ heq
        exact e.injective (Subtype.ext heq)
    exact (Nat.cast_le.mpr hcard_le).trans (hloc (ofSphereFin hd1 θ) hR)

/-- **Unit-sphere projective packing with universal constants**: there exist universal constants
`c > 0` and `ctilde > 0` such that for every `d ≥ 2` and every `0 < ε < 1` with `ε ≤ c`,
`⌊(c / ε) ^ (d - 1)⌋₊ ≥ 1` and there exists a family
`u : Fin ⌊(c / ε) ^ (d - 1)⌋₊ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` of unit vectors
whose projective classes in `TauCeti.RealProjectiveSpace (d - 1)` are pairwise more than `ε` apart
(in particular `u i ≠ u j` and `u i ≠ -u j` for `i ≠ j`) and satisfy
`|{i | √(1 - ⟪u i, θ⟫²) ≤ R}| ≤ (ctilde * R / ε) ^ (d - 1)` for all unit vectors `θ` and `R ≥ ε`. -/
theorem exists_sphere_projDist_packing :
    ∃ c > (0 : ℝ), ∃ ctilde > (0 : ℝ),
      ∀ ⦃d : ℕ⦄ (hd : 2 ≤ d) ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → ε < 1 →
        1 ≤ ⌊(c / ε) ^ (d - 1)⌋₊ ∧
        ∃ u : Fin ⌊(c / ε) ^ (d - 1)⌋₊ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∀ i j, i ≠ j →
            ε < projDist (d - 1) (ofSphereFin (by omega) (u i))
              (ofSphereFin (by omega) (u j))) ∧
          (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) ∧
          (∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {R : ℝ}, ε ≤ R →
            ((Finset.univ.filter fun i ↦
              Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
                (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R).card : ℝ) ≤
              (ctilde * R / ε) ^ (d - 1)) := by
  refine ⟨1 / 2, by positivity, 12, by positivity, fun {d} hd {ε} hε₀ hεc hε₁ ↦ ⟨?_, ?_⟩⟩
  · refine Nat.le_floor ?_
    push_cast
    exact one_le_pow₀ ((one_le_div hε₀).mpr hεc)
  · exact exists_sphere_projDist_packing_explicit hd hε₀ hε₁

end Papers.arxiv_2608_13374
