module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Robust Perceptron Cycling: Definitions and Preliminaries

Foundational definitions and preliminary structural lemmas for the robust perceptron cycling
theorem on a real inner product space `E`, following Tobias Harks, *A Robust Perceptron Cycling
Theorem and Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».IsCoerciveLinearMap`, `Papers.«arxiv-2609.18342».IsCoerciveCLM`:
  coercivity for linear and continuous linear operators, with invertibility, adjoint, and operator
  norm lemmas.
* `Papers.«arxiv-2609.18342».minLinearScore`, `Papers.«arxiv-2609.18342».maxNormFinset`,
  `Papers.«arxiv-2609.18342».unitDirection`, `Papers.«arxiv-2609.18342».IsPerceptronTrajectory`,
  `Papers.«arxiv-2609.18342».IsApproxTrajectory`, `Papers.«arxiv-2609.18342».IsExactTrajectory`,
  `Papers.«arxiv-2609.18342».IsTrajectorySegment`,
  `Papers.«arxiv-2609.18342».IsApproxTrajectorySegment`: scores, trajectories, segments, and
  infinite extension.
* `Papers.«arxiv-2609.18342».perceptronLyapunov`, `Papers.«arxiv-2609.18342».minimizingUpdates`,
  `Papers.«arxiv-2609.18342».degenerateDirections`, `Papers.«arxiv-2609.18342».faceScoreGap`:
  Lyapunov function `H`, minimizing face, compact degenerate direction set `N₀`, face stability,
  and directional bounds.
* `Papers.«arxiv-2609.18342».HasCyclingBound`: uniform linear cycling bound predicate.

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* `\label{eq:strong-positive}`: `IsCoerciveLinearMap`, `IsCoerciveCLM`
* `\label{def:B-trajectory}`: `IsPerceptronTrajectory`, `IsApproxTrajectory`, `IsExactTrajectory`,
  `IsTrajectorySegment`, `IsApproxTrajectorySegment`
* `\label{clm:H-properties}`: `perceptronLyapunov_nonneg`, `convexOn_perceptronLyapunov`,
  `perceptronLyapunov_smul_of_nonneg`, `perceptronLyapunov_eq_norm_mul_unitDirection`,
  `abs_perceptronLyapunov_sub_le`, `lipschitzWith_perceptronLyapunov`
* `\label{clm:N0-compact}`: `isCompact_degenerateDirections`
* `\label{clm:face-stability}`: `faceScoreGap`, `mem_minimizingUpdates_of_approx_of_norm_sub_le`
* `\label{clm:directional-bound}`: `inner_apply_unitDirection_eq_neg_perceptronLyapunov`,
  `norm_mem_convexHull_minimizingUpdates_ge`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_18342

section Coercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear operator `A : E →ₗ[ℝ] E` is coercive if `∃ μ > 0, ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ`. -/
def IsCoerciveLinearMap (A : E →ₗ[ℝ] E) : Prop := ∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ

theorem isCoerciveLinearMap_def (A : E →ₗ[ℝ] E) :
    IsCoerciveLinearMap A = (∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) := by
  unfold IsCoerciveLinearMap; rfl

@[simp, grind =] theorem isCoerciveLinearMap_iff (A : E →ₗ[ℝ] E) :
    IsCoerciveLinearMap A ↔ ∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
  unfold IsCoerciveLinearMap; rfl

/-- A continuous linear operator `A : E →L[ℝ] E` is coercive if
`∃ μ > 0, ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ`. -/
def IsCoerciveCLM (A : E →L[ℝ] E) : Prop := ∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ

theorem isCoerciveCLM_def (A : E →L[ℝ] E) :
    IsCoerciveCLM A = (∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) := by
  unfold IsCoerciveCLM; rfl

@[simp, grind =] theorem isCoerciveCLM_iff (A : E →L[ℝ] E) :
    IsCoerciveCLM A ↔ ∃ μ > 0, ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
  unfold IsCoerciveCLM; rfl

/-- Coercivity of `A : E →L[ℝ] E` is equivalent to coercivity of `A.toLinearMap`. -/
theorem isCoerciveCLM_iff_isCoerciveLinearMap (A : E →L[ℝ] E) :
    IsCoerciveCLM A ↔ IsCoerciveLinearMap A.toLinearMap := by
  rw [isCoerciveCLM_iff, isCoerciveLinearMap_iff]; rfl

/-- A coercive linear operator satisfies `0 < ⟪A x, x⟫_ℝ` for every nonzero vector `x`. -/
theorem IsCoerciveLinearMap.inner_pos {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {x : E}
    (hx : x ≠ 0) : 0 < ⟪A x, x⟫_ℝ := by
  rcases hA with ⟨μ, hμ, hcoer⟩
  exact lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hcoer x)

/-- A coercive linear operator has trivial kernel. -/
theorem IsCoerciveLinearMap.ker_eq_bot {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) :
    LinearMap.ker A = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0; have h := hA.inner_pos hx0
  rw [LinearMap.mem_ker.mp hx, inner_zero_left] at h; exact lt_irrefl 0 h

/-- A coercive linear operator is injective. -/
theorem IsCoerciveLinearMap.injective {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) :
    Function.Injective A := LinearMap.ker_eq_bot.mp hA.ker_eq_bot

/-- A coercive linear operator on a finite-dimensional real inner product space is surjective. -/
theorem IsCoerciveLinearMap.surjective [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : Function.Surjective A :=
  LinearMap.injective_iff_surjective.mp hA.injective

/-- A coercive linear operator on a finite-dimensional real inner product space is bijective. -/
theorem IsCoerciveLinearMap.bijective [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : Function.Bijective A := ⟨hA.injective, hA.surjective⟩

/-- A coercive linear operator on a finite-dimensional real inner product space is a unit. -/
theorem IsCoerciveLinearMap.isUnit [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : IsUnit A := (LinearMap.isUnit_iff_ker_eq_bot A).mpr hA.ker_eq_bot

/-- The adjoint of a coercive linear operator is coercive with the same modulus. -/
theorem IsCoerciveLinearMap.adjoint [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : IsCoerciveLinearMap (LinearMap.adjoint A) := by
  rcases hA with ⟨μ, hμ, hcoer⟩
  exact ⟨μ, hμ, fun x ↦ by rw [LinearMap.adjoint_inner_left, real_inner_comm]; exact hcoer x⟩

/-- A coercive linear operator on a nontrivial real inner product space is nonzero. -/
theorem IsCoerciveLinearMap.ne_zero [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : A ≠ 0 := by
  intro h0; obtain ⟨x, hx⟩ := exists_ne (0 : E); have hpos := hA.inner_pos hx
  rw [h0, LinearMap.zero_apply, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- A coercive linear operator on a nontrivial finite-dimensional space has `0 < ‖A‖`. -/
theorem IsCoerciveLinearMap.opNorm_pos [FiniteDimensional ℝ E] [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) : 0 < ‖A.toContinuousLinearMap‖ :=
  norm_pos_iff.mpr fun h0 ↦ hA.ne_zero (by ext x; simpa using DFunLike.congr_fun h0 x)

end Coercive

section NormAndAdditiveTrajectories

section AddCommGroupOnly

variable {E : Type*} [AddCommGroup E]

/-- A `U`-valued additive trajectory satisfies `u k ∈ U` and `z (k + 1) = z k + u k` for all `k`. -/
def IsPerceptronTrajectory (U : Finset E) (z u : ℕ → E) : Prop :=
  ∀ k : ℕ, u k ∈ U ∧ z (k + 1) = z k + u k

theorem isPerceptronTrajectory_def (U : Finset E) (z u : ℕ → E) :
    IsPerceptronTrajectory U z u = ∀ k : ℕ, u k ∈ U ∧ z (k + 1) = z k + u k := by
  unfold IsPerceptronTrajectory; rfl

@[simp, grind =] theorem isPerceptronTrajectory_iff (U : Finset E) (z u : ℕ → E) :
    IsPerceptronTrajectory U z u ↔ ∀ k : ℕ, u k ∈ U ∧ z (k + 1) = z k + u k := by
  unfold IsPerceptronTrajectory; rfl

/-- Every increment of a `U`-valued trajectory belongs to `U`. -/
theorem IsPerceptronTrajectory.mem {U : Finset E} {z u : ℕ → E}
    (h : IsPerceptronTrajectory U z u) (k : ℕ) : u k ∈ U := (h k).1

/-- Transition law `z (k + 1) = z k + u k` along a `U`-valued trajectory. -/
theorem IsPerceptronTrajectory.step {U : Finset E} {z u : ℕ → E}
    (h : IsPerceptronTrajectory U z u) (k : ℕ) : z (k + 1) = z k + u k := (h k).2

/-- Telescoping identity along a `U`-valued trajectory: `z k = z 0 + ∑ i ∈ Finset.range k, u i`. -/
theorem IsPerceptronTrajectory.z_eq_z_zero_add_sum {U : Finset E} {z u : ℕ → E}
    (h : IsPerceptronTrajectory U z u) (k : ℕ) : z k = z 0 + ∑ i ∈ Finset.range k, u i := by
  induction k with
  | zero => simp
  | succ k ih => rw [(h k).2, ih, Finset.sum_range_succ, add_assoc]

/-- Telescoping difference identity along a `U`-valued trajectory for `k₁ ≤ k₂`. -/
theorem IsPerceptronTrajectory.z_sub_eq_sum_Ico {U : Finset E} {z u : ℕ → E}
    (h : IsPerceptronTrajectory U z u) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    z k₂ - z k₁ = ∑ i ∈ Finset.Ico k₁ k₂, u i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, (h (k₁ + m)).2, add_sub_right_comm, ih (Nat.le_add_right k₁ m),
      Finset.sum_Ico_succ_top (Nat.le_add_right k₁ m)]

/-- A `U`-valued trajectory segment on `[k₀, k₁]` satisfies `k₀ ≤ k₁`, `u k ∈ U`, and
`z (k + 1) = z k + u k` for all `k₀ ≤ k < k₁`. -/
def IsTrajectorySegment (U : Finset E) (k₀ k₁ : ℕ) (z u : ℕ → E) : Prop :=
  k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ → u k ∈ U ∧ z (k + 1) = z k + u k

theorem isTrajectorySegment_def (U : Finset E) (k₀ k₁ : ℕ) (z u : ℕ → E) :
    IsTrajectorySegment U k₀ k₁ z u =
      (k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ → u k ∈ U ∧ z (k + 1) = z k + u k) := by
  unfold IsTrajectorySegment; rfl

@[simp, grind =] theorem isTrajectorySegment_iff (U : Finset E) (k₀ k₁ : ℕ) (z u : ℕ → E) :
    IsTrajectorySegment U k₀ k₁ z u ↔
      k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ → u k ∈ U ∧ z (k + 1) = z k + u k := by
  unfold IsTrajectorySegment; rfl

end AddCommGroupOnly

section NormedGroupOnly

variable {E : Type*} [NormedAddCommGroup E]

/-- Maximum norm `max_{u ∈ U} ‖u‖` over a finite set `U`, equal to `0` when `U` is empty. -/
noncomputable def maxNormFinset (U : Finset E) : ℝ :=
  if h : U.Nonempty then U.sup' h (fun u ↦ ‖u‖) else 0

theorem maxNormFinset_def (U : Finset E) :
    maxNormFinset U = if h : U.Nonempty then U.sup' h (fun u ↦ ‖u‖) else 0 := by
  unfold maxNormFinset; rfl

/-- Every element of `U` has norm at most `maxNormFinset U`. -/
theorem norm_le_maxNormFinset {U : Finset E} {u : E} (hu : u ∈ U) : ‖u‖ ≤ maxNormFinset U := by
  rw [maxNormFinset_def, dite_eq_left ⟨u, hu⟩]; exact Finset.le_sup' (fun v ↦ ‖v‖) hu

/-- `maxNormFinset U` is nonnegative. -/
theorem maxNormFinset_nonneg (U : Finset E) : 0 ≤ maxNormFinset U := by
  by_cases hU : U.Nonempty
  · obtain ⟨u, hu⟩ := hU; exact (norm_nonneg u).trans (norm_le_maxNormFinset hu)
  · rw [maxNormFinset_def, dite_eq_right hU]

/-- If `U` contains a nonzero element, then `0 < maxNormFinset U`. -/
theorem maxNormFinset_pos_of_exists_ne_zero {U : Finset E} (h : ∃ u ∈ U, u ≠ 0) :
    0 < maxNormFinset U := by
  rcases h with ⟨u, hu, hu0⟩; exact lt_of_lt_of_le (norm_pos_iff.mpr hu0) (norm_le_maxNormFinset hu)

/-- `maxNormFinset U = 0` if and only if every element of `U` is `0`. -/
theorem maxNormFinset_eq_zero_iff (U : Finset E) : maxNormFinset U = 0 ↔ ∀ u ∈ U, u = 0 := by
  refine ⟨fun h u hu ↦ norm_le_zero_iff.mp (h ▸ norm_le_maxNormFinset hu), fun h ↦ ?_⟩
  by_cases hU : U.Nonempty
  · rw [maxNormFinset_def, dite_eq_left hU]
    refine le_antisymm ((Finset.sup'_le_iff hU _).mpr fun v hv ↦ by simp [h v hv]) ?_
    rcases hU with ⟨u, hu⟩; exact (norm_nonneg u).trans (Finset.le_sup' (fun v ↦ ‖v‖) hu)
  · rw [maxNormFinset_def, dite_eq_right hU]

/-- Lipschitz step bound along a `U`-valued trajectory: for `k₁ ≤ k₂`,
`‖z k₂ - z k₁‖ ≤ (k₂ - k₁ : ℝ) * maxNormFinset U`. -/
theorem IsPerceptronTrajectory.norm_sub_le_mul_maxNormFinset {U : Finset E} {z u : ℕ → E}
    (h : IsPerceptronTrajectory U z u) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ‖z k₂ - z k₁‖ ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * maxNormFinset U := by
  rw [h.z_sub_eq_sum_Ico hk]
  calc
    ‖∑ i ∈ Finset.Ico k₁ k₂, u i‖ ≤ ∑ i ∈ Finset.Ico k₁ k₂, ‖u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.Ico k₁ k₂, maxNormFinset U :=
      Finset.sum_le_sum fun i _ ↦ norm_le_maxNormFinset (h i).1
    _ = ((k₂ : ℝ) - (k₁ : ℝ)) * maxNormFinset U := by simp [Nat.cast_sub hk]

end NormedGroupOnly

section NormedSpaceOnly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized unit direction `‖z‖⁻¹ • z` of a vector `z : E`. -/
noncomputable def unitDirection (z : E) : E := ‖z‖⁻¹ • z

theorem unitDirection_def (z : E) : unitDirection z = ‖z‖⁻¹ • z := by
  unfold unitDirection; rfl

@[simp, grind =] theorem unitDirection_apply (z : E) : unitDirection z = ‖z‖⁻¹ • z := by
  unfold unitDirection; rfl

/-- The unit direction of a nonzero vector has norm `1`. -/
theorem norm_unitDirection {z : E} (hz : z ≠ 0) : ‖unitDirection z‖ = 1 := by
  rw [unitDirection_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- The unit direction of a nonzero vector belongs to the unit sphere `Metric.sphere 0 1`. -/
theorem unitDirection_mem_sphere {z : E} (hz : z ≠ 0) :
    unitDirection z ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_unitDirection hz

/-- Reconstructing a vector from its norm and unit direction: `‖z‖ • unitDirection z = z`. -/
theorem norm_smul_unitDirection (z : E) : ‖z‖ • unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitDirection_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

end NormedSpaceOnly

end NormAndAdditiveTrajectories

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum inner-product score `min_{u ∈ U} ⟪c, u⟫_ℝ` over a finite set `U`, equal to `0` when
`U` is empty. -/
noncomputable def minLinearScore (U : Finset E) (c : E) : ℝ :=
  if h : U.Nonempty then U.inf' h (fun u ↦ ⟪c, u⟫_ℝ) else 0

theorem minLinearScore_def (U : Finset E) (c : E) :
    minLinearScore U c = if h : U.Nonempty then U.inf' h (fun u ↦ ⟪c, u⟫_ℝ) else 0 := by
  unfold minLinearScore; rfl

/-- `minLinearScore U c` is bounded above by `⟪c, u⟫_ℝ` for every `u ∈ U`. -/
theorem minLinearScore_le_inner {U : Finset E} {u : E} (hu : u ∈ U) (c : E) :
    minLinearScore U c ≤ ⟪c, u⟫_ℝ := by
  rw [minLinearScore_def, dite_eq_left ⟨u, hu⟩]; exact Finset.inf'_le (fun v ↦ ⟪c, v⟫_ℝ) hu

/-- When `U` is nonempty, `minLinearScore U c` is attained at some element `u ∈ U`. -/
theorem exists_mem_minLinearScore_eq {U : Finset E} (hU : U.Nonempty) (c : E) :
    ∃ u ∈ U, ⟪c, u⟫_ℝ = minLinearScore U c := by
  rw [minLinearScore_def, dite_eq_left hU]
  obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' hU (fun v ↦ ⟪c, v⟫_ℝ); exact ⟨u, hu, hmin.symm⟩

/-- For nonempty `U`, `a ≤ minLinearScore U c` iff `∀ u ∈ U, a ≤ ⟪c, u⟫_ℝ`. -/
theorem le_minLinearScore_iff {U : Finset E} (hU : U.Nonempty) {c : E} {a : ℝ} :
    a ≤ minLinearScore U c ↔ ∀ u ∈ U, a ≤ ⟪c, u⟫_ℝ := by
  rw [minLinearScore_def, dite_eq_left hU, Finset.le_inf'_iff]

@[simp, grind =] theorem minLinearScore_zero (U : Finset E) : minLinearScore U 0 = 0 := by
  by_cases hU : U.Nonempty
  · rw [minLinearScore_def, dite_eq_left hU]
    refine le_antisymm ?_ ((Finset.le_inf'_iff hU _).mpr fun _ _ ↦ by simp)
    rcases hU with ⟨u, hu⟩; exact (Finset.inf'_le (fun v ↦ ⟪(0 : E), v⟫_ℝ) hu).trans (by simp)
  · rw [minLinearScore_def, dite_eq_right hU]

/-- Positive homogeneity of `minLinearScore` under nonnegative scalar multiplication. -/
theorem minLinearScore_smul_of_nonneg (U : Finset E) (c : E) {t : ℝ} (ht : 0 ≤ t) :
    minLinearScore U (t • c) = t * minLinearScore U c := by
  by_cases hU : U.Nonempty
  · refine le_antisymm ?_ ((le_minLinearScore_iff hU).mpr fun u hu ↦ ?_)
    · obtain ⟨u, hu, heq⟩ := exists_mem_minLinearScore_eq hU c
      exact (minLinearScore_le_inner hu (t • c)).trans (by rw [real_inner_smul_left, heq])
    · rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (minLinearScore_le_inner hu c) ht
  · rw [minLinearScore_def, dite_eq_right hU, minLinearScore_def, dite_eq_right hU, mul_zero]

/-- If `0` lies in `convexHull ℝ (U : Set E)` for nonempty `U`, then `minLinearScore U c ≤ 0`. -/
theorem minLinearScore_nonpos_of_zero_mem_convexHull {U : Finset E} (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (c : E) : minLinearScore U c ≤ 0 := by
  rw [Finset.mem_convexHull] at h0; rcases h0 with ⟨w, hw0, hw1, hsum⟩
  rw [minLinearScore_def, dite_eq_left hU]
  have hsum0 : ∑ u ∈ U, w u • u = 0 := by simpa [Finset.centerMass_eq_of_sum_1 U id hw1] using hsum
  have h1 : (∑ u ∈ U, w u) * U.inf' hU (fun u ↦ ⟪c, u⟫_ℝ) ≤ ∑ u ∈ U, w u * ⟪c, u⟫_ℝ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hu ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (fun v ↦ ⟪c, v⟫_ℝ) hu) (hw0 u hu)
  have h2 : ∑ u ∈ U, w u * ⟪c, u⟫_ℝ = ⟪c, ∑ u ∈ U, w u • u⟫_ℝ := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun u _ ↦ (real_inner_smul_right c u (w u)).symm
  rw [hw1, one_mul, h2, hsum0, inner_zero_right] at h1; exact h1

/-- A `B`-approximate trajectory for `(U, A)` is a `U`-valued trajectory whose increments satisfy
`⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B` at every step `k`. -/
def IsApproxTrajectory (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ) (z u : ℕ → E) : Prop :=
  IsPerceptronTrajectory U z u ∧ ∀ k : ℕ, ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B

theorem isApproxTrajectory_def (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ) (z u : ℕ → E) :
    IsApproxTrajectory U A B z u = (IsPerceptronTrajectory U z u ∧
      ∀ k : ℕ, ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B) := by
  unfold IsApproxTrajectory; rfl

@[simp, grind =] theorem isApproxTrajectory_iff (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ)
    (z u : ℕ → E) : IsApproxTrajectory U A B z u ↔ IsPerceptronTrajectory U z u ∧
      ∀ k : ℕ, ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := by
  unfold IsApproxTrajectory; rfl

/-- Underlying `U`-valued trajectory of a `B`-approximate trajectory. -/
theorem IsApproxTrajectory.traj {U : Finset E} {A : E →ₗ[ℝ] E} {B : ℝ} {z u : ℕ → E}
    (h : IsApproxTrajectory U A B z u) : IsPerceptronTrajectory U z u := h.1

/-- `B`-approximate optimality inequality at step `k`. -/
theorem IsApproxTrajectory.score_le {U : Finset E} {A : E →ₗ[ℝ] E} {B : ℝ} {z u : ℕ → E}
    (h : IsApproxTrajectory U A B z u) (k : ℕ) :
    ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := h.2 k

/-- Monotonicity of `IsApproxTrajectory` with respect to the additive error tolerance `B`. -/
theorem IsApproxTrajectory.mono {U : Finset E} {A : E →ₗ[ℝ] E} {B₁ B₂ : ℝ} {z u : ℕ → E}
    (h : IsApproxTrajectory U A B₁ z u) (hB : B₁ ≤ B₂) : IsApproxTrajectory U A B₂ z u :=
  ⟨h.1, fun k ↦ by linarith [h.2 k]⟩

/-- For nonempty `U`, `IsApproxTrajectory U A B z u` is equivalent to pairwise `B`-optimality
against all `v ∈ U`. -/
theorem isApproxTrajectory_iff_forall_mem {U : Finset E} (hU : U.Nonempty) (A : E →ₗ[ℝ] E)
    (B : ℝ) (z u : ℕ → E) : IsApproxTrajectory U A B z u ↔
      IsPerceptronTrajectory U z u ∧ ∀ k : ℕ, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B := by
  refine ⟨fun ⟨ht, ho⟩ ↦
      ⟨ht, fun k v hv ↦ by linarith [ho k, minLinearScore_le_inner hv (A (z k))]⟩,
    fun ⟨ht, ho⟩ ↦ ⟨ht, fun k ↦ ?_⟩⟩
  obtain ⟨v, hv, heq⟩ := exists_mem_minLinearScore_eq hU (A (z k)); exact heq ▸ ho k v hv

/-- An exact trajectory for `(U, A)` is a `0`-approximate trajectory. -/
def IsExactTrajectory (U : Finset E) (A : E →ₗ[ℝ] E) (z u : ℕ → E) : Prop :=
  IsApproxTrajectory U A 0 z u

theorem isExactTrajectory_def (U : Finset E) (A : E →ₗ[ℝ] E) (z u : ℕ → E) :
    IsExactTrajectory U A z u = IsApproxTrajectory U A 0 z u := by
  unfold IsExactTrajectory; rfl

@[simp, grind =] theorem isExactTrajectory_iff (U : Finset E) (A : E →ₗ[ℝ] E) (z u : ℕ → E) :
    IsExactTrajectory U A z u ↔ IsApproxTrajectory U A 0 z u := by
  unfold IsExactTrajectory; rfl

/-- For `A = LinearMap.id` and `0 ∈ convexHull ℝ (U : Set E)`, every exact trajectory has
nonpositive Euclidean score `⟪z k, u k⟫_ℝ ≤ 0` at every step `k`. -/
theorem IsExactTrajectory.inner_nonpos_of_id {U : Finset E} (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) {z u : ℕ → E}
    (h : IsExactTrajectory U LinearMap.id z u) (k : ℕ) : ⟪z k, u k⟫_ℝ ≤ 0 := by
  have hk := h.2 k; simp only [LinearMap.id_apply, add_zero] at hk
  exact hk.trans (minLinearScore_nonpos_of_zero_mem_convexHull hU h0 (z k))

/-- A `B`-approximate trajectory segment on `[k₀, k₁]` is a trajectory segment satisfying the
`B`-approximate score inequality for all `k₀ ≤ k < k₁`. -/
def IsApproxTrajectorySegment (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ) (k₀ k₁ : ℕ)
    (z u : ℕ → E) : Prop :=
  IsTrajectorySegment U k₀ k₁ z u ∧
    ∀ k : ℕ, k₀ ≤ k → k < k₁ → ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B

theorem isApproxTrajectorySegment_def (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ) (k₀ k₁ : ℕ)
    (z u : ℕ → E) : IsApproxTrajectorySegment U A B k₀ k₁ z u = (IsTrajectorySegment U k₀ k₁ z u ∧
      ∀ k : ℕ, k₀ ≤ k → k < k₁ → ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B) := by
  unfold IsApproxTrajectorySegment; rfl

@[simp, grind =] theorem isApproxTrajectorySegment_iff (U : Finset E) (A : E →ₗ[ℝ] E) (B : ℝ)
    (k₀ k₁ : ℕ) (z u : ℕ → E) : IsApproxTrajectorySegment U A B k₀ k₁ z u ↔
      IsTrajectorySegment U k₀ k₁ z u ∧
        ∀ k : ℕ, k₀ ≤ k → k < k₁ → ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := by
  unfold IsApproxTrajectorySegment; rfl

/-- Every `B`-approximate trajectory segment on `[k₀, k₁]` over a nonempty finite set `U` with
`0 ≤ B` extends to an infinite `B`-approximate trajectory agreeing on `[0, k₁ - k₀]`. -/
theorem IsApproxTrajectorySegment.exists_isApproxTrajectory {U : Finset E} (hU : U.Nonempty)
    {A : E →ₗ[ℝ] E} {B : ℝ} (hB : 0 ≤ B) {k₀ k₁ : ℕ} {z u : ℕ → E}
    (hseg : IsApproxTrajectorySegment U A B k₀ k₁ z u) :
    ∃ z' u' : ℕ → E, IsApproxTrajectory U A B z' u' ∧ ∀ i ≤ k₁ - k₀, z' i = z (k₀ + i) := by
  let pick : E → E := fun x ↦ (exists_mem_minLinearScore_eq hU (A x)).choose
  have hpick_mem : ∀ x, pick x ∈ U := fun x ↦ (exists_mem_minLinearScore_eq hU (A x)).choose_spec.1
  have hpick_eq : ∀ x, ⟪A x, pick x⟫_ℝ = minLinearScore U (A x) := fun x ↦
    (exists_mem_minLinearScore_eq hU (A x)).choose_spec.2
  let m : ℕ := k₁ - k₀
  let recState : ℕ → E := Nat.rec (z k₀) fun i zi ↦ zi + if i < m then u (k₀ + i) else pick zi
  let u' : ℕ → E := fun i ↦ if i < m then u (k₀ + i) else pick (recState i)
  have hagree : ∀ i ≤ m, recState i = z (k₀ + i) := by
    intro i hi; induction i with
    | zero => simp [recState]
    | succ i ih =>
      have him : i < m := Nat.lt_of_succ_le hi
      change recState i + (if i < m then u (k₀ + i) else pick (recState i)) = _
      rw [ite_eq_left him, ih (Nat.le_of_lt him), Nat.add_succ,
        (hseg.1.2 (k₀ + i) (Nat.le_add_right k₀ i) (by omega)).2]
  refine ⟨recState, u', ⟨fun i ↦ ⟨?_, rfl⟩, fun i ↦ ?_⟩, hagree⟩
  · by_cases hi : i < m
    · simp only [u', ite_eq_left hi]; exact (hseg.1.2 _ (Nat.le_add_right k₀ i) (by omega)).1
    · simp only [u', ite_eq_right hi]; exact hpick_mem (recState i)
  · by_cases hi : i < m
    · simp only [u', ite_eq_left hi]; rw [hagree i (Nat.le_of_lt hi)]
      exact hseg.2 (k₀ + i) (Nat.le_add_right k₀ i) (by omega)
    · simp only [u', ite_eq_right hi, hpick_eq]; linarith

end Trajectories

section Preliminaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perceptron Lyapunov function `H(z) = -min_{u ∈ U} ⟪A z, u⟫_ℝ`. -/
noncomputable def perceptronLyapunov (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) : ℝ :=
  -minLinearScore U (A z)

theorem perceptronLyapunov_def (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) :
    perceptronLyapunov U A z = -minLinearScore U (A z) := by
  unfold perceptronLyapunov; rfl

@[simp, grind =] theorem perceptronLyapunov_apply (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) :
    perceptronLyapunov U A z = -minLinearScore U (A z) := by
  unfold perceptronLyapunov; rfl

/-- The minimizing face `ℱ(z) = argmin_{u ∈ U} ⟪A z, u⟫_ℝ` of admissible updates at state `z`. -/
noncomputable def minimizingUpdates (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) : Finset E := by
  classical exact U.filter (fun u ↦ ⟪A z, u⟫_ℝ = minLinearScore U (A z))

theorem minimizingUpdates_def (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) :
    minimizingUpdates U A z = @Finset.filter _ (fun u ↦ ⟪A z, u⟫_ℝ = minLinearScore U (A z))
      (Classical.decPred _) U := by
  unfold minimizingUpdates; rfl

@[simp, grind =] theorem mem_minimizingUpdates_iff {U : Finset E} {A : E →ₗ[ℝ] E} {z u : E} :
    u ∈ minimizingUpdates U A z ↔ u ∈ U ∧ ⟪A z, u⟫_ℝ = minLinearScore U (A z) := by
  classical simp [minimizingUpdates]

/-- The minimizing update face is a subset of `U`. -/
theorem minimizingUpdates_subset (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) :
    minimizingUpdates U A z ⊆ U := fun _ hu ↦ (mem_minimizingUpdates_iff.mp hu).1

/-- When `U` is nonempty, `minimizingUpdates U A z` is nonempty. -/
theorem minimizingUpdates_nonempty {U : Finset E} (hU : U.Nonempty) (A : E →ₗ[ℝ] E) (z : E) :
    (minimizingUpdates U A z).Nonempty := by
  obtain ⟨u, hu, heq⟩ := exists_mem_minLinearScore_eq hU (A z)
  exact ⟨u, mem_minimizingUpdates_iff.mpr ⟨hu, heq⟩⟩

/-- When `minimizingUpdates U A x ≠ U`, there exists an element of `U` outside the minimizing
face at `x`. -/
theorem exists_mem_not_mem_minimizingUpdates {U : Finset E} {A : E →ₗ[ℝ] E} {x : E}
    (hneq : minimizingUpdates U A x ≠ U) : ∃ u ∈ U, u ∉ minimizingUpdates U A x := by
  by_contra hall
  push Not at hall
  exact hneq (Finset.Subset.antisymm (minimizingUpdates_subset U A x) fun u hu ↦ hall u hu)

/-- Positive scaling of the state does not change the minimizing update face. -/
theorem minimizingUpdates_smul_of_pos (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) {t : ℝ}
    (ht : 0 < t) : minimizingUpdates U A (t • z) = minimizingUpdates U A z := by
  ext u; rw [mem_minimizingUpdates_iff, mem_minimizingUpdates_iff, map_smul, real_inner_smul_left,
    minLinearScore_smul_of_nonneg U (A z) ht.le]
  exact and_congr_right fun _ ↦ mul_right_inj' ht.ne'

/-- The set `N₀` of degenerate unit directions `θ ∈ S` where `perceptronLyapunov U A θ = 0`. -/
def degenerateDirections (U : Finset E) (A : E →ₗ[ℝ] E) : Set E :=
  {θ ∈ Metric.sphere (0 : E) 1 | perceptronLyapunov U A θ = 0}

theorem degenerateDirections_def (U : Finset E) (A : E →ₗ[ℝ] E) :
    degenerateDirections U A = {θ ∈ Metric.sphere (0 : E) 1 | perceptronLyapunov U A θ = 0} := by
  unfold degenerateDirections; rfl

@[simp, grind =] theorem mem_degenerateDirections_iff {U : Finset E} {A : E →ₗ[ℝ] E} {θ : E} :
    θ ∈ degenerateDirections U A ↔
      θ ∈ Metric.sphere (0 : E) 1 ∧ perceptronLyapunov U A θ = 0 := by
  unfold degenerateDirections; rfl

/-- Nonnegativity of `perceptronLyapunov` when `0 ∈ convexHull ℝ (U : Set E)` and `U.Nonempty`. -/
theorem perceptronLyapunov_nonneg {U : Finset E} (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (z : E) :
    0 ≤ perceptronLyapunov U A z :=
  neg_nonneg.mpr (minLinearScore_nonpos_of_zero_mem_convexHull hU h0 (A z))

/-- Representation of `perceptronLyapunov U A z` as `max_{u ∈ U} ⟪-A z, u⟫_ℝ` for nonempty `U`. -/
theorem perceptronLyapunov_eq_sup' {U : Finset E} (hU : U.Nonempty) (A : E →ₗ[ℝ] E) (z : E) :
    perceptronLyapunov U A z = U.sup' hU (fun u ↦ -⟪A z, u⟫_ℝ) := by
  rw [perceptronLyapunov_def, minLinearScore_def, dite_eq_left hU]
  refine le_antisymm ?_ ((Finset.sup'_le_iff hU _).mpr fun u hu ↦
    neg_le_neg (Finset.inf'_le (fun v ↦ ⟪A z, v⟫_ℝ) hu))
  rw [neg_le, Finset.le_inf'_iff]; intro u hu; rw [neg_le]
  exact Finset.le_sup' (fun v ↦ -⟪A z, v⟫_ℝ) hu

/-- Convexity of `perceptronLyapunov U A` on `Set.univ`. -/
theorem convexOn_perceptronLyapunov (U : Finset E) (A : E →ₗ[ℝ] E) :
    ConvexOn ℝ Set.univ (perceptronLyapunov U A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  by_cases hU : U.Nonempty
  · rw [perceptronLyapunov_eq_sup' hU, perceptronLyapunov_eq_sup' hU,
      perceptronLyapunov_eq_sup' hU, Finset.sup'_le_iff]; intro u hu
    have hlin : -⟪A (a • x + b • y), u⟫_ℝ = a * (-⟪A x, u⟫_ℝ) + b * (-⟪A y, u⟫_ℝ) := by
      rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun v ↦ -⟪A x, v⟫_ℝ) hu) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun v ↦ -⟪A y, v⟫_ℝ) hu) hb)
  · simp [minLinearScore_def, hU]

/-- Positive homogeneity of `perceptronLyapunov`. -/
theorem perceptronLyapunov_smul_of_nonneg (U : Finset E) (A : E →ₗ[ℝ] E) {t : ℝ} (ht : 0 ≤ t)
    (z : E) : perceptronLyapunov U A (t • z) = t * perceptronLyapunov U A z := by
  rw [perceptronLyapunov_def, perceptronLyapunov_def, map_smul,
    minLinearScore_smul_of_nonneg U (A z) ht, mul_neg]

/-- Radial factorization `H(z) = ‖z‖ * H(unitDirection z)` for all `z : E`. -/
theorem perceptronLyapunov_eq_norm_mul_unitDirection (U : Finset E) (A : E →ₗ[ℝ] E) (z : E) :
    perceptronLyapunov U A z = ‖z‖ * perceptronLyapunov U A (unitDirection z) := by
  conv_lhs => rw [← norm_smul_unitDirection z]
  exact perceptronLyapunov_smul_of_nonneg U A (norm_nonneg z) (unitDirection z)

/-- Cauchy–Schwarz score bound `|⟪A x, v⟫_ℝ| ≤ ‖A‖ * maxNormFinset U * ‖x‖` for `v ∈ U`. -/
theorem abs_inner_apply_le_opNorm_mul_maxNormFinset [FiniteDimensional ℝ E]
    {U : Finset E} (A : E →ₗ[ℝ] E) (x : E) {v : E} (hv : v ∈ U) :
    |⟪A x, v⟫_ℝ| ≤ ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖x‖ := by
  calc
    |⟪A x, v⟫_ℝ| ≤ ‖A x‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A.toContinuousLinearMap‖ * ‖x‖) * maxNormFinset U := by
      gcongr
      · exact A.toContinuousLinearMap.le_opNorm x
      · exact norm_le_maxNormFinset hv
    _ = ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖x‖ := by ring

/-- Global Lipschitz bound `|H(z) - H(z')| ≤ ‖A‖ * maxNormFinset U * ‖z - z'‖`. -/
theorem abs_perceptronLyapunov_sub_le [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E)
    (z z' : E) : |perceptronLyapunov U A z - perceptronLyapunov U A z'| ≤
      ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖z - z'‖ := by
  by_cases hU : U.Nonempty
  · have hbound : ∀ x y : E, perceptronLyapunov U A x - perceptronLyapunov U A y ≤
        ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖x - y‖ := by
      intro x y; obtain ⟨u, hu, heq⟩ := exists_mem_minLinearScore_eq hU (A x)
      have hcs := (abs_le.mp (abs_inner_apply_le_opNorm_mul_maxNormFinset A (y - x) hu)).2
      rw [map_sub, inner_sub_left, norm_sub_rev] at hcs
      rw [perceptronLyapunov_def, perceptronLyapunov_def, ← heq]
      linarith [minLinearScore_le_inner hu (A y)]
    exact abs_sub_le_iff.mpr ⟨hbound z z', by simpa [norm_sub_rev] using hbound z' z⟩
  · simpa [minLinearScore_def, hU] using
      mul_nonneg (mul_nonneg (norm_nonneg A.toContinuousLinearMap) (maxNormFinset_nonneg U))
        (norm_nonneg (z - z'))

/-- `perceptronLyapunov U A` is globally Lipschitz with constant
`‖A.toContinuousLinearMap‖ * maxNormFinset U`. -/
theorem lipschitzWith_perceptronLyapunov [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) :
    LipschitzWith ⟨‖A.toContinuousLinearMap‖ * maxNormFinset U,
      mul_nonneg (norm_nonneg _) (maxNormFinset_nonneg U)⟩ (perceptronLyapunov U A) := by
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]; exact abs_perceptronLyapunov_sub_le U A z z'

/-- `perceptronLyapunov U A` is continuous on a finite-dimensional real inner product space. -/
theorem continuous_perceptronLyapunov [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) :
    Continuous (perceptronLyapunov U A) := (lipschitzWith_perceptronLyapunov U A).continuous

/-- Compactness of `degenerateDirections U A` in a finite-dimensional real inner product space. -/
theorem isCompact_degenerateDirections [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) :
    IsCompact (degenerateDirections U A) :=
  (isCompact_sphere (0 : E) 1).inter_right
    (isClosed_eq (continuous_perceptronLyapunov U A) continuous_const)

/-- Score gap `g(x) = min_{u ∈ U \ ℱ(x)} (⟪A x, u⟫_ℝ - min_{v ∈ U} ⟪A x, v⟫_ℝ)` (or `0` if
`ℱ(x) = U`). -/
noncomputable def faceScoreGap (U : Finset E) (A : E →ₗ[ℝ] E) (x : E) : ℝ := by
  classical
  exact if h : (U \ minimizingUpdates U A x).Nonempty then
    (U \ minimizingUpdates U A x).inf' h (fun u ↦ ⟪A x, u⟫_ℝ - minLinearScore U (A x)) else 0

theorem faceScoreGap_def (U : Finset E) (A : E →ₗ[ℝ] E) (x : E) :
    faceScoreGap U A x = (by
      classical
      exact if h : (U \ minimizingUpdates U A x).Nonempty then
        (U \ minimizingUpdates U A x).inf' h (fun u ↦ ⟪A x, u⟫_ℝ - minLinearScore U (A x))
      else 0) := by unfold faceScoreGap; rfl

private theorem sdiff_minimizingUpdates_nonempty {U : Finset E} {A : E →ₗ[ℝ] E} {x : E}
    [DecidableEq E] (hneq : minimizingUpdates U A x ≠ U) :
    (U \ minimizingUpdates U A x).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  exact hneq (Finset.Subset.antisymm (minimizingUpdates_subset U A x) hemp)

/-- Lower bound `faceScoreGap U A x ≤ ⟪A x, w⟫_ℝ - minLinearScore U (A x)` for every
`w ∈ U \ minimizingUpdates U A x`. -/
theorem faceScoreGap_le_sub {U : Finset E} {A : E →ₗ[ℝ] E} {x w : E}
    (hwU : w ∈ U) (hw_not : w ∉ minimizingUpdates U A x) :
    faceScoreGap U A x ≤ ⟪A x, w⟫_ℝ - minLinearScore U (A x) := by
  classical
  have hw_sdiff : w ∈ U \ minimizingUpdates U A x := Finset.mem_sdiff.mpr ⟨hwU, hw_not⟩
  unfold faceScoreGap
  rw [dite_eq_left ⟨w, hw_sdiff⟩]
  exact Finset.inf'_le (fun u ↦ ⟪A x, u⟫_ℝ - minLinearScore U (A x)) hw_sdiff

/-- When `minimizingUpdates U A x = U`, `faceScoreGap U A x = 0`. -/
theorem faceScoreGap_eq_zero_of_eq {U : Finset E} {A : E →ₗ[ℝ] E} {x : E}
    (hfull : minimizingUpdates U A x = U) : faceScoreGap U A x = 0 := by
  classical
  have hne : ¬ (U \ minimizingUpdates U A x).Nonempty := by
    rw [hfull, Finset.sdiff_self]
    exact Finset.not_nonempty_empty
  unfold faceScoreGap
  rw [dite_eq_right hne]

/-- When `minimizingUpdates U A x ≠ U`, `0 < faceScoreGap U A x`. -/
theorem faceScoreGap_pos {U : Finset E} {A : E →ₗ[ℝ] E} {x : E}
    (hneq : minimizingUpdates U A x ≠ U) : 0 < faceScoreGap U A x := by
  classical
  have hne := sdiff_minimizingUpdates_nonempty hneq
  unfold faceScoreGap; rw [dite_eq_left hne, Finset.lt_inf'_iff]; intro u hu
  rw [Finset.mem_sdiff] at hu
  have hne_eq : ⟪A x, u⟫_ℝ ≠ minLinearScore U (A x) := fun heq ↦
    hu.2 (mem_minimizingUpdates_iff.mpr ⟨hu.1, heq⟩)
  exact sub_pos.mpr (lt_of_le_of_ne (minLinearScore_le_inner hu.1 (A x)) hne_eq.symm)

/-- When `minimizingUpdates U A x ≠ U`, `0 < ‖A.toContinuousLinearMap‖ * maxNormFinset U`. -/
theorem opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {x : E} (hneq : minimizingUpdates U A x ≠ U) :
    0 < ‖A.toContinuousLinearMap‖ * maxNormFinset U := by
  classical
  obtain ⟨u, hu⟩ := sdiff_minimizingUpdates_nonempty hneq; rw [Finset.mem_sdiff] at hu
  obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq ⟨u, hu.1⟩ (A x)
  have hne_score : ⟪A x, u⟫_ℝ ≠ ⟪A x, v⟫_ℝ := fun heq ↦
    hu.2 (mem_minimizingUpdates_iff.mpr ⟨hu.1, heq.trans hveq⟩)
  have hA_pos : 0 < ‖A.toContinuousLinearMap‖ := norm_pos_iff.mpr fun h0 ↦
    hne_score (by have := DFunLike.congr_fun h0 x; simp at this; simp [this])
  refine mul_pos hA_pos (maxNormFinset_pos_of_exists_ne_zero ?_)
  by_cases hu0 : u = 0
  · exact ⟨v, hv, fun hv0 ↦ hne_score (by simp [hu0, hv0])⟩
  · exact ⟨u, hu.1, hu0⟩

/-- Local stability of the minimizing face: if `minimizingUpdates U A x ≠ U`, `x'` is within
`faceScoreGap U A x / (4 * ‖A‖ * maxNormFinset U)` of `x`, and `β < faceScoreGap U A x / 2`, then
every `β`-optimal element of `U` at `x'` belongs to `minimizingUpdates U A x`. -/
theorem mem_minimizingUpdates_of_approx_of_norm_sub_le [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {x x' u : E} {β : ℝ}
    (hu : u ∈ U) (hopt : ⟪A x', u⟫_ℝ ≤ minLinearScore U (A x') + β)
    (hcond : minimizingUpdates U A x = U ∨
      ‖x' - x‖ ≤ faceScoreGap U A x / (4 * (‖A.toContinuousLinearMap‖ * maxNormFinset U)) ∧
        β < faceScoreGap U A x / 2) : u ∈ minimizingUpdates U A x := by
  rcases hcond with hfull | ⟨hdist, hβ⟩
  · rwa [hfull]
  · by_cases hfull : minimizingUpdates U A x = U
    · rwa [hfull]
    · by_contra hu_not
      have hgap_le : faceScoreGap U A x ≤ ⟪A x, u⟫_ℝ - minLinearScore U (A x) :=
        faceScoreGap_le_sub hu hu_not
      let b : ℝ := ‖A.toContinuousLinearMap‖ * maxNormFinset U
      have hb_pos : 0 < b := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne hfull
      have hscore_diff : ∀ v ∈ U, |⟪A x', v⟫_ℝ - ⟪A x, v⟫_ℝ| ≤ b * ‖x' - x‖ := fun v hv ↦ by
        rw [← inner_sub_left, ← map_sub]
        exact abs_inner_apply_le_opNorm_mul_maxNormFinset A (x' - x) hv
      obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq ⟨u, hu⟩ (A x)
      have h4b : 0 < 4 * b := by positivity
      linarith [(abs_le.mp (hscore_diff u hu)).1, minLinearScore_le_inner hv (A x'),
        (abs_le.mp (hscore_diff v hv)).2, (le_div_iff₀ h4b).mp hdist]

/-- Every convex combination `w ∈ convexHull ℝ (minimizingUpdates U A z : Set E)` satisfies
`⟪A (unitDirection z), w⟫_ℝ = -perceptronLyapunov U A (unitDirection z)` when `z ≠ 0`. -/
theorem inner_apply_unitDirection_eq_neg_perceptronLyapunov {U : Finset E} {A : E →ₗ[ℝ] E}
    {z w : E} (hz : z ≠ 0) (hw : w ∈ convexHull ℝ (minimizingUpdates U A z : Set E)) :
    ⟪A (unitDirection z), w⟫_ℝ = -perceptronLyapunov U A (unitDirection z) := by
  have hface : minimizingUpdates U A z = minimizingUpdates U A (unitDirection z) :=
    (minimizingUpdates_smul_of_pos U A z (inv_pos.mpr (norm_pos_iff.mpr hz))).symm
  rw [hface, Finset.mem_convexHull] at hw; rcases hw with ⟨c, _, hc1, hsum⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hc1] at hsum; simp only [id_eq] at hsum
  rw [← hsum, inner_sum]
  have hterm : ∀ u ∈ minimizingUpdates U A (unitDirection z),
      ⟪A (unitDirection z), c u • u⟫_ℝ = c u * (-perceptronLyapunov U A (unitDirection z)) := by
    intro u hu
    rw [real_inner_smul_right, (mem_minimizingUpdates_iff.mp hu).2, perceptronLyapunov_def, neg_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hc1, one_mul]

/-- Directional minimizer bound in product form: if `U` is nonempty, `0 ∈ convexHull ℝ (U : Set E)`,
`z ≠ 0`, and `w ∈ convexHull ℝ (minimizingUpdates U A z : Set E)`, then
`perceptronLyapunov U A (unitDirection z) ≤ ‖A.toContinuousLinearMap‖ * ‖w‖`. -/
theorem perceptronLyapunov_le_opNorm_mul_norm_of_mem_convexHull [FiniteDimensional ℝ E]
    {U : Finset E} (hU : U.Nonempty) (h0 : (0 : E) ∈ convexHull ℝ (U : Set E))
    {A : E →ₗ[ℝ] E} {z w : E} (hz : z ≠ 0)
    (hw : w ∈ convexHull ℝ (minimizingUpdates U A z : Set E)) :
    perceptronLyapunov U A (unitDirection z) ≤ ‖A.toContinuousLinearMap‖ * ‖w‖ := by
  have hnonneg := perceptronLyapunov_nonneg hU h0 A (unitDirection z)
  have hinner := inner_apply_unitDirection_eq_neg_perceptronLyapunov hz hw
  calc
    perceptronLyapunov U A (unitDirection z)
        = |perceptronLyapunov U A (unitDirection z)| := (abs_of_nonneg hnonneg).symm
    _ = |⟪A (unitDirection z), w⟫_ℝ| := by rw [hinner, abs_neg]
    _ ≤ ‖A (unitDirection z)‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A.toContinuousLinearMap‖ * ‖unitDirection z‖) * ‖w‖ := by
      gcongr; exact A.toContinuousLinearMap.le_opNorm (unitDirection z)
    _ = ‖A.toContinuousLinearMap‖ * ‖w‖ := by rw [norm_unitDirection hz, mul_one]

/-- Directional minimizer bound in division form: when `A ≠ 0`,
`perceptronLyapunov U A (unitDirection z) / ‖A‖ ≤ ‖w‖`. -/
theorem norm_mem_convexHull_minimizingUpdates_ge [FiniteDimensional ℝ E]
    {U : Finset E} (hU : U.Nonempty) (h0 : (0 : E) ∈ convexHull ℝ (U : Set E))
    {A : E →ₗ[ℝ] E} (hA : A ≠ 0) {z w : E} (hz : z ≠ 0)
    (hw : w ∈ convexHull ℝ (minimizingUpdates U A z : Set E)) :
    perceptronLyapunov U A (unitDirection z) / ‖A.toContinuousLinearMap‖ ≤ ‖w‖ := by
  have hApos : 0 < ‖A.toContinuousLinearMap‖ :=
    norm_pos_iff.mpr fun h0' ↦ hA (by ext x; simpa using DFunLike.congr_fun h0' x)
  rw [div_le_iff₀ hApos, mul_comm]
  exact perceptronLyapunov_le_opNorm_mul_norm_of_mem_convexHull hU h0 hz hw

end Preliminaries

/-- Uniform linear cycling bound predicate: `1 ≤ C` and for every `B ≥ 0` and every `B`-approximate
trajectory `(z, u)` for `(U, A)`, `‖z k‖ ≤ C * (1 + ‖z 0‖ + B)` for all `k`. -/
def HasCyclingBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A : E →ₗ[ℝ] E) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E, IsApproxTrajectory U A B z u →
    ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)

theorem hasCyclingBound_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A : E →ₗ[ℝ] E) (C : ℝ) :
    HasCyclingBound E U A C = (1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E,
      IsApproxTrajectory U A B z u → ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)) := by
  unfold HasCyclingBound; rfl

@[simp, grind =] theorem hasCyclingBound_iff (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (C : ℝ) :
    HasCyclingBound E U A C ↔ 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E,
      IsApproxTrajectory U A B z u → ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := by
  unfold HasCyclingBound; rfl

/-- The constant in `HasCyclingBound` satisfies `1 ≤ C`. -/
theorem HasCyclingBound.one_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {C : ℝ} (h : HasCyclingBound E U A C) : 1 ≤ C := h.1

/-- Pointwise norm bound from `HasCyclingBound`. -/
theorem HasCyclingBound.norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {C : ℝ} (h : HasCyclingBound E U A C)
    {B : ℝ} (hB : 0 ≤ B) {z u : ℕ → E} (htraj : IsApproxTrajectory U A B z u) (k : ℕ) :
    ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := h.2 B hB z u htraj k

end Papers.arxiv_2609_18342
