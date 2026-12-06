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

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.Analysis.Convex.Recession.Basic

import TauCeti.Analysis.Convex.Midpoint

/-!
# Preliminaries on Norms, Distance Functions, Strong Quasiconvexity, and Horizon Cones

This module formalizes Section 1 (Introduction and Preliminaries) of V. S. T. Long and
N. M. Nam, *On the Strong Quasiconvexity of Norms and Distance Functions* (`arXiv:2605.25614v2`),
under standard Lean axioms.

It establishes the foundational ambient carriers and preliminary results used throughout the
paper on the Euclidean space `EuclideanSpace ℝ (Fin n)` and general real normed spaces:
1. Canonical `ℓ_p`-norms (`toPiLp`, `lpNorm`, `lpSeminorm`), continuity of arbitrary seminorms
   and norms on `EuclideanSpace ℝ (Fin n)`, planar coordinate constructors (`vec2`), and closed/open
   `ℓ_p`-balls and `ℓ_p`-spheres (`lpClosedBall`, `lpSphere`, `lpClosedBallZero`, `lpSphereZero`).
2. The distance function `normDist` associated with an arbitrary norm (modeled as a definite
   `Seminorm ℝ (EuclideanSpace ℝ (Fin n))`) and a target set `Ω`, agreement with `Metric.infDist`
   for the Euclidean norm, and explicit radial distance formulas to closed `ℓ_p` and Euclidean
   balls.
3. Extended-real and real-valued `σ`-quasiconvexity and `σ`-strong quasiconvexity on nonempty
   convex subsets (`IsSigmaQuasiconvexERealOn`, `IsSigmaStronglyQuasiconvexERealOn`,
   `IsSigmaQuasiconvexOn`, `IsSigmaStronglyQuasiconvexOn`), equivalence with `StrongQuasiconvexOn`,
   and extension to closures under continuity.
4. The horizon cone `horizonConeAt C x` of a set `C` at `x ∈ C`, the basepoint-free horizon
   (recession) cone `horizonCone C`, and basepoint independence on closed convex sets.
5. Jensen's midpoint convexity theorem on closed intervals `[a, b]`.

## Main declarations

* `Papers.arxiv_2605_25614.toPiLp`, `Papers.arxiv_2605_25614.lpNorm`,
  `Papers.arxiv_2605_25614.lpSeminorm`, `Papers.arxiv_2605_25614.isDefinite_lpSeminorm`,
  `Papers.arxiv_2605_25614.norm_le_lpNorm`: `ℓ_p`-norms on `EuclideanSpace ℝ (Fin n)` and the
  comparison `‖x‖ ≤ lpNorm p x` for `1 ≤ p ≤ 2`.
* `Papers.arxiv_2605_25614.seminorm_le_sum_mul_norm`,
  `Papers.arxiv_2605_25614.continuous_seminorm_euclidean`: coordinate Euclidean norm bound and
  continuity of every seminorm on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2605_25614.vec2`, `Papers.arxiv_2605_25614.norm_vec2_sq`,
  `Papers.arxiv_2605_25614.lpNorm_one_vec2`, `Papers.arxiv_2605_25614.lpNorm_top_vec2`:
  planar vector constructor and explicit `ℓ_2`, `ℓ_1`, and `ℓ_∞` norm formulas.
* `Papers.arxiv_2605_25614.lpClosedBall`, `Papers.arxiv_2605_25614.lpSphere`,
  `Papers.arxiv_2605_25614.lpClosedBallZero`, `Papers.arxiv_2605_25614.lpSphereZero`,
  `Papers.arxiv_2605_25614.isClosed_lpClosedBall`,
  `Papers.arxiv_2605_25614.convex_lpClosedBall`,
  `Papers.arxiv_2605_25614.isBounded_lpClosedBall`,
  `Papers.arxiv_2605_25614.isOpen_lpBall`, `Papers.arxiv_2605_25614.convex_lpBall`,
  `Papers.arxiv_2605_25614.isBounded_lpBall`: closed/open `ℓ_p`-balls and `ℓ_p`-spheres.
* `Papers.arxiv_2605_25614.normDist`, `Papers.arxiv_2605_25614.normDist_normSeminorm`,
  `Papers.arxiv_2605_25614.normDist_lpClosedBallZero_eq_max`,
  `Papers.arxiv_2605_25614.infDist_closedBall_zero_eq_max`,
  `Papers.arxiv_2605_25614.infDist_closedBall_eq_max`: norm-induced distance function and closed
  ball distance formulas.
* `Papers.arxiv_2605_25614.IsSigmaQuasiconvexERealOn`,
  `Papers.arxiv_2605_25614.IsSigmaStronglyQuasiconvexERealOn`,
  `Papers.arxiv_2605_25614.IsSigmaQuasiconvexOn`,
  `Papers.arxiv_2605_25614.IsSigmaStronglyQuasiconvexOn`,
  `Papers.arxiv_2605_25614.isSigmaQuasiconvexOn_iff_strongQuasiconvexOn`,
  `Papers.arxiv_2605_25614.isSigmaStronglyQuasiconvexOn_iff_strongQuasiconvexOn`,
  `Papers.arxiv_2605_25614.IsSigmaStronglyQuasiconvexOn.closure`: `σ`-quasiconvexity and
  `σ`-strong quasiconvexity.
* `Papers.arxiv_2605_25614.horizonConeAt`, `Papers.arxiv_2605_25614.horizonCone`,
  `Papers.arxiv_2605_25614.horizonConeAt_eq_horizonCone`,
  `Papers.arxiv_2605_25614.horizonConeAt_eq_of_mem`: horizon cone and basepoint independence.
* `Papers.arxiv_2605_25614.convexOn_Icc_of_midpoint`,
  `Papers.arxiv_2605_25614.apply_combo_le_of_midpoint_Icc`: convexity of continuous
  midpoint-convex functions on `[a, b]`.

## Source correspondence

Read against `LN-Strong_quasiconvexity-260828_to_Arxiv.tex` (Section 1, lines 83–160):
* Lines 101–109 (`ℓ_p`-norms, balls `𝔹^p[c; r]`, `𝔹^p_r`, and spheres `𝕊^p[c; r]`, `𝕊^p_r`):
  `toPiLp`, `lpNorm`, `lpSeminorm`, `norm_le_lpNorm`, `seminorm_le_sum_mul_norm`,
  `continuous_seminorm_euclidean`, `vec2`, `lpClosedBall`, `lpSphere`, `lpClosedBallZero`,
  `lpSphereZero`.
* Lines 110–116 (distance function `d_Ω` associated with an arbitrary norm): `normDist`,
  `normDist_normSeminorm`, `normDist_lpClosedBallZero_eq_max`, `infDist_closedBall_zero_eq_max`,
  `infDist_closedBall_eq_max`.
* Definition 1.1 (lines 119–125): `IsSigmaQuasiconvexERealOn`,
  `IsSigmaStronglyQuasiconvexERealOn`, `IsSigmaQuasiconvexOn`, `IsSigmaStronglyQuasiconvexOn`,
  `isSigmaQuasiconvexOn_iff_strongQuasiconvexOn`,
  `isSigmaStronglyQuasiconvexOn_iff_strongQuasiconvexOn`, `IsSigmaStronglyQuasiconvexOn.closure`.
* Definition 1.2 and basepoint independence (lines 128–138): `horizonConeAt`, `horizonCone`,
  `horizonConeAt_eq_horizonCone`, `horizonConeAt_eq_of_mem`.
* Theorem 1.3 (lines 142–156): `convexOn_Icc_of_midpoint`,
  `apply_combo_le_of_midpoint_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_25614

/-! ### 1. `ℓ_p`-Norms, Arbitrary Seminorms, Planar Vectors, Balls, and Spheres -/

section LpNormAndBalls

/-- Canonical linear equivalence identifying `EuclideanSpace ℝ (Fin n)` with
`PiLp p (fun _ : Fin n ↦ ℝ)` via the underlying coordinate space `Fin n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def toPiLp (p : ℝ≥0∞) {n : ℕ} : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] PiLp p (fun _ : Fin n ↦ ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm

/-- Definitional unfolding of `toPiLp`. -/
theorem toPiLp_def (p : ℝ≥0∞) {n : ℕ} :
    toPiLp p (n := n) =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm := rfl

@[simp, grind =]
theorem toPiLp_apply (p : ℝ≥0∞) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    toPiLp p x i = x i := rfl

@[simp]
theorem toPiLp_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : toPiLp 2 x = x := rfl

/-- The `ℓ_p`-quantity `‖x‖_p` on `EuclideanSpace ℝ (Fin n)`, defined as the `PiLp p` norm of
`toPiLp p x`. For `1 ≤ p`, this is the standard `ℓ_p`-norm on `ℝ^n`. -/
@[expose, nolint defsWithUnderscore]
def lpNorm (p : ℝ≥0∞) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖toPiLp p x‖

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def (p : ℝ≥0∞) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = ‖toPiLp p x‖ := rfl

@[simp, grind =]
theorem lpNorm_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lpNorm 2 x = ‖x‖ := by
  simp [lpNorm_def]

@[simp]
theorem lpNorm_zero (p : ℝ≥0∞) (n : ℕ) : lpNorm p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [lpNorm_def, map_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [PiLp.norm_eq_card]
  · rcases eq_or_ne p ∞ with rfl | hpt
    · rw [← PiLp.norm_ofLp, WithLp.ofLp_zero, norm_zero]
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos]
      simp [Real.zero_rpow hpos.ne', Real.zero_rpow (inv_ne_zero hpos.ne')]

@[simp]
theorem lpNorm_neg (p : ℝ≥0∞) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (-x) = lpNorm p x := by
  rw [lpNorm_def, lpNorm_def, map_neg]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [PiLp.norm_eq_card]
  · rcases eq_or_ne p ∞ with rfl | hpt
    · rw [← PiLp.norm_ofLp, ← PiLp.norm_ofLp, WithLp.ofLp_neg, norm_neg]
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      simp [PiLp.norm_eq_sum hpos]

/-- Nonnegativity of `lpNorm p x` on `EuclideanSpace ℝ (Fin n)`. -/
theorem lpNorm_nonneg (p : ℝ≥0∞) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lpNorm p x := by
  rw [lpNorm_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rcases eq_or_ne p ∞ with rfl | hpt
    · rw [← PiLp.norm_ofLp]
      exact norm_nonneg _
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Absolute homogeneity of `lpNorm p` for `0 < p`. -/
theorem lpNorm_smul {p : ℝ≥0∞} {n : ℕ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [lpNorm_def, lpNorm_def, map_smul, ← PiLp.norm_ofLp, ← PiLp.norm_ofLp, WithLp.ofLp_smul,
      norm_smul, Real.norm_eq_abs]
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
    rw [lpNorm_def, lpNorm_def, map_smul, PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
    have hsum : ∑ i : Fin n, ‖(c • toPiLp p x) i‖ ^ p.toReal =
        |c| ^ p.toReal * ∑ i : Fin n, ‖toPiLp p x i‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hpos.ne', Real.rpow_one]

/-- Definiteness of `lpNorm p` for `1 ≤ p`: `lpNorm p x = 0` holds if and only if `x = 0`. -/
theorem lpNorm_eq_zero_iff {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ (Fin n)} :
    lpNorm p x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_def, norm_eq_zero, map_eq_zero_iff (toPiLp p) (toPiLp p).injective]

/-- Triangle inequality for `lpNorm p` when `1 ≤ p`. -/
theorem lpNorm_add_le {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [lpNorm_def, map_add] using norm_add_le (toPiLp p x) (toPiLp p y)

/-- Power-sum identity `lpNorm p x ^ p.toReal = ∑ i, |x i| ^ p.toReal` for finite `p ≥ 1`. -/
theorem lpNorm_rpow_eq_sum {p : ℝ≥0∞} {n : ℕ} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x ^ p.toReal = ∑ i : Fin n, |x i| ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  rw [lpNorm_def, PiLp.norm_eq_sum hp0,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toPiLp_apply, Real.norm_eq_abs]

/-- Monotonicity of `ℓ_p`-norms between `p` and `2`: for `1 ≤ p ≤ 2`, the Euclidean norm `‖x‖` is
bounded above by `lpNorm p x`. -/
theorem norm_le_lpNorm {p : ℝ≥0∞} {n : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ lpNorm p x := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  have hp_le_two : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp2
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < lpNorm p x :=
      lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm (mt (lpNorm_eq_zero_iff hp1).mp hx))
    let u : EuclideanSpace ℝ (Fin n) := (lpNorm p x)⁻¹ • x
    have hu_norm : lpNorm p u = 1 := by
      rw [lpNorm_smul (zero_lt_one.trans_le hp1), abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hu_sum : ∑ i : Fin n, |u i| ^ p.toReal = 1 := by
      rw [← lpNorm_rpow_eq_sum hp1 hpt u, hu_norm, Real.one_rpow]
    have hu_coord_sq : ∀ i : Fin n, ‖u i‖ ^ 2 ≤ |u i| ^ p.toReal := fun i ↦ by
      have hui_rpow : |u i| ^ p.toReal ≤ 1 := by
        rw [← hu_sum]
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (u j)) _)
          (Finset.mem_univ i)
      have hui_le_one : |u i| ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge hui_rpow (Real.one_lt_rpow hgt hp0)
      rw [Real.norm_eq_abs]
      by_cases hui0 : u i = 0
      · simp [hui0, hp0.ne']
      · have hui_pos : 0 < |u i| := abs_pos.mpr hui0
        calc
          |u i| ^ 2 = |u i| ^ (2 : ℝ) := (Real.rpow_natCast |u i| 2).symm
          _ ≤ |u i| ^ p.toReal := Real.rpow_le_rpow_of_exponent_ge hui_pos hui_le_one hp_le_two
    have hu_l2_sq : ‖u‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, ← hu_sum]
      exact Finset.sum_le_sum fun i _ ↦ hu_coord_sq i
    have hu_l2 : ‖u‖ ≤ 1 := by
      nlinarith [norm_nonneg u]
    have hx_eq : x = lpNorm p x • u := by
      simp [u, smul_smul, hpos.ne']
    calc
      ‖x‖ = ‖lpNorm p x • u‖ := congrArg norm hx_eq
      _ = lpNorm p x * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ ≤ lpNorm p x * 1 := mul_le_mul_of_nonneg_left hu_l2 hpos.le
      _ = lpNorm p x := mul_one _

/-- The `ℓ_p`-norm on `EuclideanSpace ℝ (Fin n)` for `1 ≤ p`, bundled as a `Seminorm`. -/
@[expose, nolint defsWithUnderscore]
def lpSeminorm (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  have : Fact (1 ≤ p) := ⟨hp⟩
  (normSeminorm ℝ (PiLp p (fun _ : Fin n ↦ ℝ))).comp (toPiLp p).toLinearMap

/-- Definitional unfolding of `lpSeminorm`. -/
theorem lpSeminorm_def (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    lpSeminorm n p hp =
      (have : Fact (1 ≤ p) := ⟨hp⟩
      (normSeminorm ℝ (PiLp p (fun _ : Fin n ↦ ℝ))).comp (toPiLp p).toLinearMap) := rfl

@[simp, grind =]
theorem lpSeminorm_apply (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    lpSeminorm n p hp x = lpNorm p x := rfl

/-- For `1 ≤ p`, `lpSeminorm n p hp` is definite (`Seminorm.IsDefinite`). -/
theorem isDefinite_lpSeminorm (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (lpSeminorm n p hp).IsDefinite := by
  intro x hx
  rw [lpSeminorm_apply] at hx
  exact (lpNorm_eq_zero_iff hp).mp hx

/-- Every real seminorm `N` on `EuclideanSpace ℝ (Fin n)` is bounded above by a constant multiple
`(∑ i, N (EuclideanSpace.single i 1)) * ‖x‖` of the Euclidean norm. -/
theorem seminorm_le_sum_mul_norm {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    N x ≤ (∑ i : Fin n, N (EuclideanSpace.single i 1)) * ‖x‖ := by
  have hx : ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) = x := by
    have hrepr := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hrepr
  calc
    N x = N (∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ)) := by rw [hx]
    _ ≤ ∑ i : Fin n, N (x i • EuclideanSpace.single i (1 : ℝ)) :=
      Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) Finset.univ _
    _ = ∑ i : Fin n, ‖x i‖ * N (EuclideanSpace.single i (1 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul N (x i) _
    _ ≤ ∑ i : Fin n, ‖x‖ * N (EuclideanSpace.single i (1 : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (apply_nonneg N _)
    _ = (∑ i : Fin n, N (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is continuous with respect to the Euclidean
topology. -/
theorem continuous_seminorm_euclidean {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous N := by
  let K : ℝ≥0 := ⟨∑ i : Fin n, N (EuclideanSpace.single i 1),
    Finset.sum_nonneg fun i _ ↦ apply_nonneg N _⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have habs : |N x - N y| ≤ N (x - y) := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h := map_add_le_add N (x - y) y
      rw [sub_add_cancel] at h
      linarith
    · have h := map_add_le_add N (y - x) x
      rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h
      linarith
  exact habs.trans (seminorm_le_sum_mul_norm N (x - y))

/-- Coordinate constructor `(u, v)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
def vec2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (u v : ℝ) : vec2 u v = WithLp.toLp 2 ![u, v] := rfl

@[simp, grind =]
theorem vec2_zero (u v : ℝ) : vec2 u v 0 = u := rfl

@[simp, grind =]
theorem vec2_one (u v : ℝ) : vec2 u v 1 = v := rfl

/-- Coordinatewise addition for `vec2`. -/
theorem vec2_add (u₁ v₁ u₂ v₂ : ℝ) :
    vec2 u₁ v₁ + vec2 u₂ v₂ = vec2 (u₁ + u₂) (v₁ + v₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction for `vec2`. -/
theorem vec2_sub (u₁ v₁ u₂ v₂ : ℝ) :
    vec2 u₁ v₁ - vec2 u₂ v₂ = vec2 (u₁ - u₂) (v₁ - v₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication for `vec2`. -/
theorem vec2_smul (c u v : ℝ) :
    c • vec2 u v = vec2 (c * u) (c * v) := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm formula `‖vec2 u v‖ ^ 2 = u ^ 2 + v ^ 2` on `ℝ²`. -/
theorem norm_vec2_sq (u v : ℝ) : ‖vec2 u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, vec2_zero, vec2_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- Explicit `ℓ_1`-norm formula `lpNorm 1 (vec2 u v) = |u| + |v|` on `ℝ²`. -/
theorem lpNorm_one_vec2 (u v : ℝ) : lpNorm 1 (vec2 u v) = |u| + |v| := by
  rw [lpNorm_def, PiLp.norm_eq_of_L1, Fin.sum_univ_two, toPiLp_apply, toPiLp_apply, vec2_zero,
    vec2_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Explicit `ℓ_∞`-norm formula `lpNorm ⊤ (vec2 u v) = max |u| |v|` on `ℝ²`. -/
theorem lpNorm_top_vec2 (u v : ℝ) : lpNorm ⊤ (vec2 u v) = max |u| |v| := by
  rw [lpNorm_def, ← PiLp.norm_ofLp]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (toPiLp ⊤ (vec2 u v))) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (toPiLp ⊤ (vec2 u v))) 1

/-- The closed `ℓ_p`-ball `{x | lpNorm p (x - c) ≤ r}` in `EuclideanSpace ℝ (Fin n)` with center
`c` and radius `r`. -/
@[expose, nolint defsWithUnderscore]
def lpClosedBall (p : ℝ≥0∞) {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm p (x - c) ≤ r}

/-- The `ℓ_p`-sphere `{x | lpNorm p (x - c) = r}` in `EuclideanSpace ℝ (Fin n)` with center `c`
and radius `r`. -/
@[expose, nolint defsWithUnderscore]
def lpSphere (p : ℝ≥0∞) {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm p (x - c) = r}

/-- The closed `ℓ_p`-ball centered at the origin with radius `r` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def lpClosedBallZero (p : ℝ≥0∞) {n : ℕ} (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  lpClosedBall p 0 r

/-- The `ℓ_p`-sphere centered at the origin with radius `r` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def lpSphereZero (p : ℝ≥0∞) {n : ℕ} (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  lpSphere p 0 r

/-- Definitional unfolding of `lpClosedBall`. -/
theorem lpClosedBall_def (p : ℝ≥0∞) {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lpClosedBall p c r = {x | lpNorm p (x - c) ≤ r} := rfl

/-- Definitional unfolding of `lpSphere`. -/
theorem lpSphere_def (p : ℝ≥0∞) {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lpSphere p c r = {x | lpNorm p (x - c) = r} := rfl

/-- Definitional unfolding of `lpClosedBallZero`. -/
theorem lpClosedBallZero_def (p : ℝ≥0∞) {n : ℕ} (r : ℝ) :
    lpClosedBallZero (n := n) p r = lpClosedBall p 0 r := rfl

/-- Definitional unfolding of `lpSphereZero`. -/
theorem lpSphereZero_def (p : ℝ≥0∞) {n : ℕ} (r : ℝ) :
    lpSphereZero (n := n) p r = lpSphere p 0 r := rfl

@[simp, grind =]
theorem mem_lpClosedBall_iff {p : ℝ≥0∞} {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ lpClosedBall p c r ↔ lpNorm p (x - c) ≤ r := Iff.rfl

@[simp, grind =]
theorem mem_lpSphere_iff {p : ℝ≥0∞} {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ lpSphere p c r ↔ lpNorm p (x - c) = r := Iff.rfl

@[simp, grind =]
theorem mem_lpClosedBallZero_iff {p : ℝ≥0∞} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ lpClosedBallZero p r ↔ lpNorm p x ≤ r := by
  simp [lpClosedBallZero_def]

@[simp, grind =]
theorem mem_lpSphereZero_iff {p : ℝ≥0∞} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ lpSphereZero p r ↔ lpNorm p x = r := by
  simp [lpSphereZero_def]

@[simp]
theorem lpClosedBall_two {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lpClosedBall 2 c r = Metric.closedBall c r := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm]

@[simp]
theorem lpSphere_two {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lpSphere 2 c r = Metric.sphere c r := by
  ext x
  rw [mem_lpSphere_iff, Metric.mem_sphere, lpNorm_two, dist_eq_norm]

@[simp]
theorem lpClosedBallZero_two {n : ℕ} (r : ℝ) :
    lpClosedBallZero (n := n) 2 r = Metric.closedBall 0 r := by
  rw [lpClosedBallZero_def, lpClosedBall_two]

@[simp]
theorem lpSphereZero_two {n : ℕ} (r : ℝ) :
    lpSphereZero (n := n) 2 r = Metric.sphere 0 r := by
  rw [lpSphereZero_def, lpSphere_two]

/-- For `1 ≤ p`, the closed `ℓ_p`-ball `lpClosedBall p c r` is closed in `EuclideanSpace ℝ (Fin n)`.
-/
theorem isClosed_lpClosedBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsClosed (lpClosedBall p c r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let e := (toPiLp p (n := n)).toContinuousLinearEquiv
  have heq : lpClosedBall p c r = e ⁻¹' Metric.closedBall (e c) r := by
    ext x
    simp [e, lpClosedBall_def, lpNorm_def, Metric.mem_closedBall, dist_eq_norm, ← map_sub]
  rw [heq]
  exact Metric.isClosed_closedBall.preimage e.continuous

/-- For `1 ≤ p`, the closed `ℓ_p`-ball `lpClosedBall p c r` is convex. -/
theorem convex_lpClosedBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (lpClosedBall p c r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have heq : lpClosedBall p c r =
      (toPiLp p (n := n)).toLinearMap ⁻¹' Metric.closedBall (toPiLp p c) r := by
    ext x
    simp [lpClosedBall_def, lpNorm_def, Metric.mem_closedBall, dist_eq_norm, ← map_sub]
  rw [heq]
  exact (convex_closedBall (toPiLp p c) r).linear_preimage (toPiLp p).toLinearMap

/-- For `1 ≤ p`, the closed `ℓ_p`-ball `lpClosedBall p c r` is bounded in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_lpClosedBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Bornology.IsBounded (lpClosedBall p c r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let e := (toPiLp p (n := n)).toContinuousLinearEquiv
  have heq : lpClosedBall p c r = e.symm '' Metric.closedBall (e c) r := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : e x - e c = toPiLp p (x - c) := (map_sub (toPiLp p) x c).symm
      rw [hsub, ← lpNorm_def]
      exact mem_lpClosedBall_iff.mp hx
    · rintro ⟨y, hy, rfl⟩
      rw [mem_lpClosedBall_iff, lpNorm_def, map_sub]
      have hy' : ‖y - e c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have he : toPiLp p (e.symm y) = y := e.apply_symm_apply y
      rwa [he]
  rw [heq]
  exact (ContinuousLinearMap.lipschitzWith e.symm.toContinuousLinearMap).isBounded_image
    Metric.isBounded_closedBall

/-- For `1 ≤ p`, the open `ℓ_p`-ball `{x | lpNorm p (x - c) < r}` is open in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_lpBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | lpNorm p (x - c) < r} := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let e := (toPiLp p (n := n)).toContinuousLinearEquiv
  have heq : {x : EuclideanSpace ℝ (Fin n) | lpNorm p (x - c) < r} = e ⁻¹' Metric.ball (e c) r := by
    ext x
    simp [e, lpNorm_def, Metric.mem_ball, dist_eq_norm, ← map_sub]
  rw [heq]
  exact Metric.isOpen_ball.preimage e.continuous

/-- For `1 ≤ p`, the open `ℓ_p`-ball `{x | lpNorm p (x - c) < r}` is convex. -/
theorem convex_lpBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | lpNorm p (x - c) < r} := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have heq : {x : EuclideanSpace ℝ (Fin n) | lpNorm p (x - c) < r} =
      (toPiLp p (n := n)).toLinearMap ⁻¹' Metric.ball (toPiLp p c) r := by
    ext x
    simp [lpNorm_def, Metric.mem_ball, dist_eq_norm, ← map_sub]
  rw [heq]
  exact (convex_ball (toPiLp p c) r).linear_preimage (toPiLp p).toLinearMap

/-- For `1 ≤ p`, the open `ℓ_p`-ball `{x | lpNorm p (x - c) < r}` is bounded in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_lpBall {p : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | lpNorm p (x - c) < r} :=
  (isBounded_lpClosedBall hp c r).subset fun _ hx ↦ mem_lpClosedBall_iff.mpr (le_of_lt hx)

end LpNormAndBalls

/-! ### 2. Distance Function Associated with an Arbitrary Norm -/

section NormDist

/-- The distance function `d_Ω(x) = inf {N(x - y) | y ∈ Ω}` associated with a seminorm `N` and a
subset `Ω` of `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def normDist {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun y ↦ N (x - y)) '' Ω)

/-- Definitional unfolding of `normDist`. -/
theorem normDist_def {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    normDist N Ω x = sInf ((fun y ↦ N (x - y)) '' Ω) := rfl

@[simp]
theorem normDist_normSeminorm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    normDist (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) Ω x = Metric.infDist x Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · rw [normDist_def, Set.image_empty, Real.sInf_empty, Metric.infDist_empty]
  · have hfun : (fun y ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (x - y)) = dist x := by
      ext y
      simp [dist_eq_norm]
    rw [normDist_def, hfun]
    exact (isGLB_csInf (hΩ.image _) ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩).unique
      (Metric.isGLB_infDist hΩ)

/-- Nonnegativity of `normDist N Ω x`. -/
theorem normDist_nonneg {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ normDist N Ω x :=
  Real.sInf_nonneg fun _ ⟨y, _, hr⟩ ↦ hr ▸ apply_nonneg N (x - y)

/-- For any `y ∈ Ω`, `normDist N Ω x ≤ N (x - y)`. -/
theorem normDist_le_of_mem {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    normDist N Ω x ≤ N (x - y) :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ apply_nonneg N (x - z)⟩ ⟨y, hy, rfl⟩

/-- Greatest-lower-bound characterization of `normDist N Ω x` for nonempty `Ω`. -/
theorem le_normDist_iff {n : ℕ} {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    r ≤ normDist N Ω x ↔ ∀ y ∈ Ω, r ≤ N (x - y) := by
  have hbdd : BddBelow ((fun y ↦ N (x - y)) '' Ω) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact apply_nonneg N (x - z)
  rw [normDist_def, le_csInf_iff hbdd (hΩ.image _)]
  simp

/-- At any point `x ∈ Ω`, `normDist N Ω x` vanishes. -/
theorem normDist_eq_zero_of_mem {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    normDist N Ω x = 0 :=
  le_antisymm ((normDist_le_of_mem N hx).trans_eq (by simp)) (normDist_nonneg N Ω x)

/-- Explicit formula for the `ℓ_p`-distance (`1 ≤ p`) to the closed `ℓ_p`-ball of radius `R ≥ 0`
centered at the origin:
`normDist (lpSeminorm n p hp) (lpClosedBallZero p R) x = max (lpNorm p x - R) 0`. -/
theorem normDist_lpClosedBallZero_eq_max {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    normDist (lpSeminorm n p hp) (lpClosedBallZero p R) x = max (lpNorm p x - R) 0 := by
  rcases le_or_gt (lpNorm p x) R with hle | hgt
  · have hx : x ∈ lpClosedBallZero p R := mem_lpClosedBallZero_iff.mpr hle
    rw [normDist_eq_zero_of_mem _ hx, max_eq_right (sub_nonpos.mpr hle)]
  · have hpos : 0 < lpNorm p x := hR.trans_lt hgt
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ lpClosedBallZero p R := by
      simp [hR]
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    refine le_antisymm ?_ ?_
    · let y : EuclideanSpace ℝ (Fin n) := (R / lpNorm p x) • x
      have hy_mem : y ∈ lpClosedBallZero p R := by
        rw [mem_lpClosedBallZero_iff, lpNorm_smul (zero_lt_one.trans_le hp),
          abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']
      have hsub : x - y = (1 - R / lpNorm p x) • x := by
        dsimp [y]
        rw [sub_smul, one_smul]
      have hcoeff : 0 ≤ 1 - R / lpNorm p x :=
        sub_nonneg.mpr ((div_le_one hpos).mpr hgt.le)
      calc
        normDist (lpSeminorm n p hp) (lpClosedBallZero p R) x ≤ lpSeminorm n p hp (x - y) :=
          normDist_le_of_mem _ hy_mem
        _ = lpNorm p ((1 - R / lpNorm p x) • x) := by rw [lpSeminorm_apply, hsub]
        _ = (1 - R / lpNorm p x) * lpNorm p x := by
          rw [lpNorm_smul (zero_lt_one.trans_le hp), abs_of_nonneg hcoeff]
        _ = lpNorm p x - R := by
          rw [sub_mul, one_mul, div_mul_cancel₀ R hpos.ne']
    · refine (le_normDist_iff ⟨0, h0_mem⟩).mpr fun y hy ↦ ?_
      rw [mem_lpClosedBallZero_iff] at hy
      rw [lpSeminorm_apply]
      have htri : lpNorm p x ≤ lpNorm p (x - y) + lpNorm p y := by
        simpa only [sub_add_cancel] using lpNorm_add_le hp (x - y) y
      linarith

/-- Explicit formula for the Euclidean distance to `Metric.closedBall 0 R` (`0 ≤ R`):
`Metric.infDist x (Metric.closedBall 0 R) = max (‖x‖ - R) 0`. -/
theorem infDist_closedBall_zero_eq_max {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (Metric.closedBall 0 R) = max (‖x‖ - R) 0 := by
  have hsem : lpSeminorm n 2 (by norm_num) = normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext v
    simp
  have h := normDist_lpClosedBallZero_eq_max (n := n) (p := 2) (by norm_num) hR x
  rwa [hsem, lpClosedBallZero_two, normDist_normSeminorm, lpNorm_two] at h

/-- Explicit formula for the Euclidean distance to `Metric.closedBall c R` (`0 ≤ R`):
`Metric.infDist x (Metric.closedBall c R) = max (‖x - c‖ - R) 0`. -/
theorem infDist_closedBall_eq_max {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (Metric.closedBall c R) = max (‖x - c‖ - R) 0 := by
  have hne_c : (Metric.closedBall c R).Nonempty := Metric.nonempty_closedBall.mpr hR
  have hne_0 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    Metric.nonempty_closedBall.mpr hR
  have himg : (dist x ·) '' Metric.closedBall c R =
      (dist (x - c) ·) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    ext d
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y - c, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      · simp [dist_eq_norm, sub_sub_sub_cancel_right]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z + c, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      · simp [dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]
  have heq : Metric.infDist x (Metric.closedBall c R) =
      Metric.infDist (x - c) (Metric.closedBall 0 R) :=
    (Metric.isGLB_infDist hne_c).unique (himg ▸ Metric.isGLB_infDist hne_0)
  rw [heq, infDist_closedBall_zero_eq_max hR (x - c)]

end NormDist

/-! ### 3. `σ`-Quasiconvexity and `σ`-Strong Quasiconvexity -/

section SigmaQuasiconvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real `σ`-quasiconvexity on a subset `C` of a real normed space `E`: `C` is nonempty
and convex, `0 ≤ σ`, and for all `x, y ∈ C` and `lam ∈ (0, 1)`,
`f (lam • x + (1 - lam) • y) ≤ max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2` in `EReal`.
-/
@[expose, nolint defsWithUnderscore]
def IsSigmaQuasiconvexERealOn (C : Set E) (σ : ℝ) (f : E → EReal) : Prop :=
  C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      f (lam • x + (1 - lam) • y) ≤
        max (f x) (f y) - ((σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Extended-real `σ`-strong quasiconvexity on `C`: `0 < σ` and `f` is `σ`-quasiconvex on `C`. -/
@[expose, nolint defsWithUnderscore]
def IsSigmaStronglyQuasiconvexERealOn (C : Set E) (σ : ℝ) (f : E → EReal) : Prop :=
  0 < σ ∧ IsSigmaQuasiconvexERealOn C σ f

/-- Real-valued `σ`-quasiconvexity on a subset `C` of a real normed space `E`: `C` is nonempty and
convex, `0 ≤ σ`, and for all `x, y ∈ C` and `lam ∈ (0, 1)`,
`f (lam • x + (1 - lam) • y) ≤ max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2`. -/
@[expose, nolint defsWithUnderscore]
def IsSigmaQuasiconvexOn (C : Set E) (σ : ℝ) (f : E → ℝ) : Prop :=
  C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      f (lam • x + (1 - lam) • y) ≤
        max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2

/-- Real-valued `σ`-strong quasiconvexity on `C`: `0 < σ` and `f` is `σ`-quasiconvex on `C`. -/
@[expose, nolint defsWithUnderscore]
def IsSigmaStronglyQuasiconvexOn (C : Set E) (σ : ℝ) (f : E → ℝ) : Prop :=
  0 < σ ∧ IsSigmaQuasiconvexOn C σ f

/-- Definitional unfolding of `IsSigmaQuasiconvexERealOn`. -/
theorem isSigmaQuasiconvexERealOn_def (C : Set E) (σ : ℝ) (f : E → EReal) :
    IsSigmaQuasiconvexERealOn C σ f =
      (C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
          f (lam • x + (1 - lam) • y) ≤
            max (f x) (f y) - ((σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Definitional unfolding of `IsSigmaStronglyQuasiconvexERealOn`. -/
theorem isSigmaStronglyQuasiconvexERealOn_def (C : Set E) (σ : ℝ) (f : E → EReal) :
    IsSigmaStronglyQuasiconvexERealOn C σ f = (0 < σ ∧ IsSigmaQuasiconvexERealOn C σ f) := rfl

/-- Definitional unfolding of `IsSigmaQuasiconvexOn`. -/
theorem isSigmaQuasiconvexOn_def (C : Set E) (σ : ℝ) (f : E → ℝ) :
    IsSigmaQuasiconvexOn C σ f =
      (C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
          f (lam • x + (1 - lam) • y) ≤
            max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2) := rfl

/-- Definitional unfolding of `IsSigmaStronglyQuasiconvexOn`. -/
theorem isSigmaStronglyQuasiconvexOn_def (C : Set E) (σ : ℝ) (f : E → ℝ) :
    IsSigmaStronglyQuasiconvexOn C σ f = (0 < σ ∧ IsSigmaQuasiconvexOn C σ f) := rfl

@[grind =]
theorem isSigmaQuasiconvexERealOn_iff {C : Set E} {σ : ℝ} {f : E → EReal} :
    IsSigmaQuasiconvexERealOn C σ f ↔
      C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
          f (lam • x + (1 - lam) • y) ≤
            max (f x) (f y) - ((σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl

@[grind =]
theorem isSigmaStronglyQuasiconvexERealOn_iff {C : Set E} {σ : ℝ} {f : E → EReal} :
    IsSigmaStronglyQuasiconvexERealOn C σ f ↔ 0 < σ ∧ IsSigmaQuasiconvexERealOn C σ f := Iff.rfl

@[grind =]
theorem isSigmaQuasiconvexOn_iff {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaQuasiconvexOn C σ f ↔
      C.Nonempty ∧ Convex ℝ C ∧ 0 ≤ σ ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
          f (lam • x + (1 - lam) • y) ≤
            max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 := Iff.rfl

@[grind =]
theorem isSigmaStronglyQuasiconvexOn_iff {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaStronglyQuasiconvexOn C σ f ↔ 0 < σ ∧ IsSigmaQuasiconvexOn C σ f := Iff.rfl

@[simp]
theorem isSigmaQuasiconvexERealOn_coe_iff {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaQuasiconvexERealOn C σ (fun x ↦ (f x : EReal)) ↔ IsSigmaQuasiconvexOn C σ f := by
  rw [isSigmaQuasiconvexERealOn_iff, isSigmaQuasiconvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₃_congr fun lam _ _ ↦ ?_
  have hmax : max (f x : EReal) (f y : EReal) = ((max (f x) (f y) : ℝ) : EReal) := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
    · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]
  rw [hmax, ← EReal.coe_sub, EReal.coe_le_coe_iff]

@[simp]
theorem isSigmaStronglyQuasiconvexERealOn_coe_iff {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaStronglyQuasiconvexERealOn C σ (fun x ↦ (f x : EReal)) ↔
      IsSigmaStronglyQuasiconvexOn C σ f := by
  rw [isSigmaStronglyQuasiconvexERealOn_iff, isSigmaStronglyQuasiconvexOn_iff,
    isSigmaQuasiconvexERealOn_coe_iff]

/-- Equivalence between `IsSigmaQuasiconvexOn C σ f` and
`C.Nonempty ∧ 0 ≤ σ ∧ StrongQuasiconvexOn C σ f`. -/
theorem isSigmaQuasiconvexOn_iff_strongQuasiconvexOn {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaQuasiconvexOn C σ f ↔ C.Nonempty ∧ 0 ≤ σ ∧ StrongQuasiconvexOn C σ f := by
  rw [isSigmaQuasiconvexOn_iff, strongQuasiconvexOn_def, uniformQuasiconvexOn_iff]
  constructor
  · rintro ⟨hne, hconv, hσ, h⟩
    refine ⟨hne, hσ, hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · have hb_eq : b = 1 - a := by linarith
        subst hb_eq
        have ha_lt : a < 1 := by linarith
        have hstep := h hx hy ha_pos ha_lt
        have hmod : a * (1 - a) * (σ / 2 * ‖x - y‖ ^ 2) = σ / 2 * a * (1 - a) * ‖x - y‖ ^ 2 := by
          ring
        rwa [hmod]
  · rintro ⟨hne, hσ, hconv, h⟩
    refine ⟨hne, hconv, hσ, fun x hx y hy lam hlam0 hlam1 ↦ ?_⟩
    have hstep := h hx hy hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
    have hmod : lam * (1 - lam) * (σ / 2 * ‖x - y‖ ^ 2) =
        σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 := by
      ring
    rwa [← hmod]

/-- Equivalence between `IsSigmaStronglyQuasiconvexOn C σ f` and
`C.Nonempty ∧ 0 < σ ∧ StrongQuasiconvexOn C σ f`. -/
theorem isSigmaStronglyQuasiconvexOn_iff_strongQuasiconvexOn {C : Set E} {σ : ℝ} {f : E → ℝ} :
    IsSigmaStronglyQuasiconvexOn C σ f ↔ C.Nonempty ∧ 0 < σ ∧ StrongQuasiconvexOn C σ f := by
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff_strongQuasiconvexOn]
  constructor
  · rintro ⟨hσ, hne, _, hsq⟩
    exact ⟨hne, hσ, hsq⟩
  · rintro ⟨hne, hσ, hsq⟩
    exact ⟨hσ, hne, hσ.le, hsq⟩

/-- If `f : E → ℝ` is `σ`-quasiconvex on `C` and continuous on `closure C`, then `f` is
`σ`-quasiconvex on `closure C`. -/
theorem IsSigmaQuasiconvexOn.closure {C : Set E} {σ : ℝ} {f : E → ℝ}
    (hf : IsSigmaQuasiconvexOn C σ f) (hcont : ContinuousOn f (_root_.closure C)) :
    IsSigmaQuasiconvexOn (_root_.closure C) σ f := by
  rcases hf with ⟨hne, hconv, hσ, hqc⟩
  refine ⟨hne.closure, hconv.closure, hσ, fun x hx y hy lam hlam0 hlam1 ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp hy
  let w : ℕ → E := fun k ↦ lam • u k + (1 - lam) • v k
  have hw_mem : ∀ k, w k ∈ C := fun k ↦
    hconv (hu_mem k) (hv_mem k) hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
  have hw_lim : Tendsto w atTop (𝓝 (lam • x + (1 - lam) • y)) :=
    (hu_lim.const_smul lam).add (hv_lim.const_smul (1 - lam))
  have hz_cl : lam • x + (1 - lam) • y ∈ _root_.closure C :=
    hconv.closure hx hy hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
  have hfu : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x)) :=
    (hcont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun k ↦ subset_closure (hu_mem k)))
  have hfv : Tendsto (fun k ↦ f (v k)) atTop (𝓝 (f y)) :=
    (hcont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k ↦ subset_closure (hv_mem k)))
  have hfw : Tendsto (fun k ↦ f (w k)) atTop (𝓝 (f (lam • x + (1 - lam) • y))) :=
    (hcont _ hz_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim
        (Eventually.of_forall fun k ↦ subset_closure (hw_mem k)))
  have hrhs : Tendsto
      (fun k ↦ max (f (u k)) (f (v k)) - σ / 2 * lam * (1 - lam) * ‖u k - v k‖ ^ 2)
      atTop (𝓝 (max (f x) (f y) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2)) :=
    (hfu.max hfv).sub (((hu_lim.sub hv_lim).norm.pow 2).const_mul (σ / 2 * lam * (1 - lam)))
  exact le_of_tendsto_of_tendsto hfw hrhs
    (Eventually.of_forall fun k ↦ hqc (hu_mem k) (hv_mem k) hlam0 hlam1)

/-- If `f : E → ℝ` is `σ`-strongly quasiconvex on `C` and continuous on `closure C`, then `f` is
`σ`-strongly quasiconvex on `closure C`. -/
theorem IsSigmaStronglyQuasiconvexOn.closure {C : Set E} {σ : ℝ} {f : E → ℝ}
    (hf : IsSigmaStronglyQuasiconvexOn C σ f) (hcont : ContinuousOn f (_root_.closure C)) :
    IsSigmaStronglyQuasiconvexOn (_root_.closure C) σ f :=
  ⟨hf.1, hf.2.closure hcont⟩

end SigmaQuasiconvex

/-! ### 4. Horizon Cone and Basepoint Independence -/

section HorizonCone

/-- The horizon cone `C_∞(x) = {v ∈ E | ∀ t ≥ 0, x + t • v ∈ C}` of a subset `C` at a point `x`. -/
@[expose, nolint defsWithUnderscore]
def horizonConeAt {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) (x : E) : Set E :=
  {v : E | ∀ t : ℝ, 0 ≤ t → x + t • v ∈ C}

/-- The basepoint-free horizon (recession) cone `C_∞` of a subset `C`, given as the carrier set of
`Set.recessionCone ℝ C`. -/
@[expose, nolint defsWithUnderscore]
def horizonCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) : Set E :=
  (Set.recessionCone ℝ C : Set E)

/-- Definitional unfolding of `horizonConeAt`. -/
theorem horizonConeAt_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) (x : E) :
    horizonConeAt C x = {v : E | ∀ t : ℝ, 0 ≤ t → x + t • v ∈ C} := rfl

/-- Definitional unfolding of `horizonCone`. -/
theorem horizonCone_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) :
    horizonCone C = (Set.recessionCone ℝ C : Set E) := rfl

@[simp, grind =]
theorem mem_horizonConeAt_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {x v : E} :
    v ∈ horizonConeAt C x ↔ ∀ t : ℝ, 0 ≤ t → x + t • v ∈ C := Iff.rfl

@[simp, grind =]
theorem mem_horizonCone_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {v : E} :
    v ∈ horizonCone C ↔ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ C := by
  rw [horizonCone_def, SetLike.mem_coe, Set.mem_recessionCone]

/-- Basepoint independence of the horizon cone: for any closed convex set `C` in a real normed
space and any `x ∈ C`, `horizonConeAt C x = horizonCone C`. -/
theorem horizonConeAt_eq_horizonCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x : E} (hx : x ∈ C) :
    horizonConeAt C x = horizonCone C := by
  ext v
  rw [mem_horizonConeAt_iff, mem_horizonCone_iff]
  refine ⟨fun hv y hy t ht ↦ ?_, fun hv t ht ↦ hv x hx t ht⟩
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let z : ℕ → E := fun k ↦ (1 - a k) • y + a k • (x + (t / a k) • v)
  have hz_mem : ∀ k : ℕ, z k ∈ C := fun k ↦ by
    have hak_pos : 0 < a k := by positivity
    have hak_le : a k ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity)
    exact hC_conv hy (hv (t / a k) (div_nonneg ht hak_pos.le))
      (sub_nonneg.mpr hak_le) hak_pos.le (sub_add_cancel 1 (a k))
  have hz_eq : z = fun k ↦ (1 - a k) • y + a k • x + t • v := by
    ext k
    have hak_ne : a k ≠ 0 := one_div_ne_zero (by positivity)
    dsimp [z]
    rw [smul_add, smul_smul, mul_div_cancel₀ t hak_ne, add_assoc]
  have hz_lim : Tendsto z atTop (𝓝 (y + t • v)) := by
    rw [hz_eq]
    have h1 : Tendsto (fun k ↦ (1 - a k) • y) atTop (𝓝 ((1 - (0 : ℝ)) • y)) :=
      (tendsto_const_nhds.sub ha_tendsto).smul_const y
    have h2 : Tendsto (fun k ↦ a k • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      ha_tendsto.smul_const x
    simpa using (h1.add h2).add tendsto_const_nhds
  exact hC_closed.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem)

/-- For any closed convex subset `C` of a real normed space and any `x, y ∈ C`, the horizon cones
`horizonConeAt C x` and `horizonConeAt C y` coincide. -/
theorem horizonConeAt_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) :
    horizonConeAt C x = horizonConeAt C y :=
  (horizonConeAt_eq_horizonCone hC_closed hC_conv hx).trans
    (horizonConeAt_eq_horizonCone hC_closed hC_conv hy).symm

end HorizonCone

/-! ### 5. Continuous Midpoint-Convex Functions on `[a, b]` -/

section MidpointConvexIcc

/-- A continuous real-valued function `h` on `[a, b]` satisfying the midpoint convexity inequality
`h ((s + t) / 2) ≤ (h s + h t) / 2` for all `s, t ∈ [a, b]` is convex on `[a, b]`. -/
theorem convexOn_Icc_of_midpoint {a b : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b))
    (hmid : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, h ((s + t) / 2) ≤ (h s + h t) / 2) :
    ConvexOn ℝ (Set.Icc a b) h := by
  refine TauCeti.convexOn_of_midpoint (convex_Icc a b) hcont.upperSemicontinuousOn
    fun s hs t ht ↦ ?_
  have hst : midpoint ℝ s t = (s + t) / 2 := by
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [hst]
  exact hmid s hs t ht

/-- Pointwise convex combination inequality on `[a, b]` for a continuous midpoint-convex function
`h`: for all `s, t ∈ [a, b]` and `lam ∈ [0, 1]`,
`h ((1 - lam) * s + lam * t) ≤ (1 - lam) * h s + lam * h t`. -/
theorem apply_combo_le_of_midpoint_Icc {a b : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b))
    (hmid : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, h ((s + t) / 2) ≤ (h s + h t) / 2)
    {s t lam : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hlam : lam ∈ Set.Icc 0 1) :
    h ((1 - lam) * s + lam * t) ≤ (1 - lam) * h s + lam * h t := by
  have hconv := convexOn_Icc_of_midpoint hcont hmid
  simpa only [smul_eq_mul] using
    hconv.2 hs ht (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)

end MidpointConvexIcc

end Papers.arxiv_2605_25614
