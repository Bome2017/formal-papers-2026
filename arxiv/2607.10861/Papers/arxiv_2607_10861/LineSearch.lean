module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.UniformRegularity
public import Papers.arxiv_2607_10861.MetricGradient

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Riemannian Line-Search Method and Convergence Analysis

Section 7 (`sec:algorithmLS`, lines 2192--2455 of `Part_I_Final.tex`)
of Song, Xue, Yuan, and Yue (*Optimization on Affine-Transversal Hilbert Submanifolds: Part I*,
`arXiv:2607.10861`): Algorithms 1--2, sublevel `X`, Assumption 7.1, Remark 7.1, stopping and
Newton-step regularity, Lemma 7.1, Theorem 7.1, and projected-gradient sequence existence.

## Main declarations

- `feasibleSublevel`, `isBounded_feasibleSublevel`, `ArmijoCondition`,
  `armijoCondition_iff_ambGrad`, `IsDescentDirectionAt`, `IsDescentAngleCondition`
- `projGradDir`, `stopping_norm_equivalence`, `exists_projGradDir_descent_bounds`,
  `isDescentDirectionAt_projGradDir`, `retraction_newton_step_spec`
- `armijo_secondOrder_decrease`, `armijo_satisfied_of_le`, `armijo_rejected_gt`,
  `exists_armijo_exponent`, `armijoBacktrackExponent`, `armijoBacktrackStep`,
  `armijoBacktrackStep_spec`
- `IsLineSearchSequence`, `iterate_mem_feasibleSublevel`, `armijo_sufficient_decrease_all`,
  `armijo_sufficient_decrease`, `summable_sufficientDecrease`, `tendsto_riemannianGrad_norm_zero`,
  `tendsto_riemannianGrad_norm_zero_of_projGradDir`, `exists_projGrad_lineSearch_sequence`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace

section SublevelAndArmijo
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The feasible sublevel set `X = {x ∈ feasibleSet M B | J.val x ≤ J.val x₀}`. -/
def feasibleSublevel (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x₀ : E) : Set E := {x ∈ feasibleSet M B | J.val x ≤ J.val x₀}
theorem feasibleSublevel_def (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x₀ : E) :
    feasibleSublevel J M B x₀ = {x ∈ feasibleSet M B | J.val x ≤ J.val x₀} := rfl
@[simp] theorem mem_feasibleSublevel_iff {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {B : AffineConstraint E Y} {x₀ x : E} :
    x ∈ feasibleSublevel J M B x₀ ↔ (x ∈ M.carrier ∧ B.op x = B.rhs) ∧ J.val x ≤ J.val x₀ := by
  simp only [feasibleSublevel_def, Set.mem_ofPred_eq, mem_feasibleSet_iff]
/-- Every point of `feasibleSublevel J M B x₀` lies in `feasibleSet M B`. -/
theorem feasibleSublevel_subset_feasibleSet (J : CoerciveObjective E)
    (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (x₀ : E) :
    feasibleSublevel J M B x₀ ⊆ feasibleSet M B := fun _ hx ↦ hx.1
/-- The initial point `x₀` belongs to `feasibleSublevel J M B x₀` when `x₀ ∈ feasibleSet M B`. -/
theorem self_mem_feasibleSublevel {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x₀ : E} (hx₀ : x₀ ∈ feasibleSet M B) :
    x₀ ∈ feasibleSublevel J M B x₀ := ⟨hx₀, le_rfl⟩
/-- Coercivity of `J` implies `feasibleSublevel J M B x₀` is bounded. -/
theorem isBounded_feasibleSublevel (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x₀ : E) : Bornology.IsBounded (feasibleSublevel J M B x₀) :=
  (J.sublevel_bounded (J.val x₀)).subset fun _ hx ↦ hx.2

/-- The Armijo condition along `uniformRetract` at `x` with step size `α` and direction `d`. -/
def ArmijoCondition (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (c : ℝ) (x : E) (α : ℝ) (d : E) : Prop :=
  J.val (uniformRetract R P B S x (-(α • d))) ≤ J.val x - c * α * ⟪riemannianGrad J M B x, d⟫_ℝ
theorem armijoCondition_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (c : ℝ) (x : E) (α : ℝ) (d : E) : ArmijoCondition J R P B S c x α d ↔
    J.val (uniformRetract R P B S x (-(α • d))) ≤
      J.val x - c * α * ⟪riemannianGrad J M B x, d⟫_ℝ := Iff.rfl
/-- Ambient gradient equivalence for `ArmijoCondition` when `d ∈ feasibleTangent M B x`. -/
theorem armijoCondition_iff_ambGrad {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {R : GlobalRetraction M} {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    {S : Set E} {c : ℝ} {x : E} {α : ℝ} {d : E} (hd : d ∈ feasibleTangent M B x) :
    ArmijoCondition J R P B S c x α d ↔
      J.val (uniformRetract R P B S x (-(α • d))) ≤ J.val x - c * α * ⟪J.ambGrad x, d⟫_ℝ := by
  rw [armijoCondition_def, inner_riemannianGrad_eq hd, J.ambGrad_def]

/-- Pointwise descent-angle condition at `x` along `d`, guarded when `riemannianGrad = 0`. -/
def IsDescentDirectionAt (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (K_a : ℝ) (x d : E) : Prop :=
  0 < K_a ∧ d ∈ feasibleTangent M B x ∧ (riemannianGrad J M B x ≠ 0 →
    ‖d‖ = 1 ∧ K_a * ‖riemannianGrad J M B x‖ ≤ ⟪d, riemannianGrad J M B x⟫_ℝ)
theorem isDescentDirectionAt_def (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (K_a : ℝ) (x d : E) :
    IsDescentDirectionAt J M B K_a x d ↔ 0 < K_a ∧ d ∈ feasibleTangent M B x ∧
      (riemannianGrad J M B x ≠ 0 → ‖d‖ = 1 ∧
        K_a * ‖riemannianGrad J M B x‖ ≤ ⟪d, riemannianGrad J M B x⟫_ℝ) := Iff.rfl
@[simp] theorem isDescentDirectionAt_iff (J : CoerciveObjective E)
    (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (K_a : ℝ) (x d : E) :
    IsDescentDirectionAt J M B K_a x d ↔ 0 < K_a ∧ (d ∈ M.tangentSpace x ∧ B.op d = 0) ∧
      (riemannianGrad J M B x ≠ 0 → ‖d‖ = 1 ∧
        K_a * ‖riemannianGrad J M B x‖ ≤ ⟪d, riemannianGrad J M B x⟫_ℝ) := by
  simp only [isDescentDirectionAt_def, mem_feasibleTangent_iff]

/-- Uniform descent-angle condition along sequences `x` and `d` (Assumption 7.1). -/
def IsDescentAngleCondition (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (K_a : ℝ) (x d : ℕ → E) : Prop :=
  0 < K_a ∧ ∀ k : ℕ, d k ∈ feasibleTangent M B (x k) ∧ ‖d k‖ = 1 ∧
    K_a * ‖riemannianGrad J M B (x k)‖ ≤ ⟪d k, riemannianGrad J M B (x k)⟫_ℝ
theorem isDescentAngleCondition_def (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (K_a : ℝ) (x d : ℕ → E) :
    IsDescentAngleCondition J M B K_a x d ↔ 0 < K_a ∧ ∀ k : ℕ, d k ∈ feasibleTangent M B (x k) ∧
      ‖d k‖ = 1 ∧ K_a * ‖riemannianGrad J M B (x k)‖ ≤ ⟪d k, riemannianGrad J M B (x k)⟫_ℝ :=
  Iff.rfl
@[simp] theorem isDescentAngleCondition_iff (J : CoerciveObjective E)
    (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (K_a : ℝ) (x d : ℕ → E) :
    IsDescentAngleCondition J M B K_a x d ↔ 0 < K_a ∧ ∀ k : ℕ, (d k ∈ M.tangentSpace (x k) ∧
      B.op (d k) = 0) ∧ ‖d k‖ = 1 ∧
        K_a * ‖riemannianGrad J M B (x k)‖ ≤ ⟪d k, riemannianGrad J M B (x k)⟫_ℝ := by
  simp only [isDescentAngleCondition_def, mem_feasibleTangent_iff]
/-- `IsDescentAngleCondition` yields `IsDescentDirectionAt` at every index `k`. -/
theorem IsDescentAngleCondition.isDescentDirectionAt {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {B : AffineConstraint E Y} {K_a : ℝ} {x d : ℕ → E}
    (h : IsDescentAngleCondition J M B K_a x d) (k : ℕ) :
    IsDescentDirectionAt J M B K_a (x k) (d k) := ⟨h.1, (h.2 k).1, fun _ ↦ (h.2 k).2⟩
end SublevelAndArmijo

section SearchDirectionAndStopping
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E}

/-- Normalized projection-induced search direction `G_x / ‖G_x‖`, totalized to `0` at `G_x = 0`. -/
noncomputable def projGradDir (J : CoerciveObjective E) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) : E := ‖projGrad J P B x‖⁻¹ • projGrad J P B x
theorem projGradDir_def (J : CoerciveObjective E) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) :
    projGradDir J P B x = ‖projGrad J P B x‖⁻¹ • projGrad J P B x := rfl
/-- `projGradDir J P B x` lies in `feasibleTangent M B x` when `couplingOp P B x` is invertible. -/
theorem projGradDir_mem (J : CoerciveObjective E) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    projGradDir J P B x ∈ feasibleTangent M B x :=
  Submodule.smul_mem _ _ (projGrad_mem J P B hx hL)
/-- Totalized-value guard: `projGradDir J P B x = 0` when `projGrad J P B x = 0`. -/
theorem projGradDir_eq_zero_of_projGrad_eq_zero {J : CoerciveObjective E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {x : E}
    (h : projGrad J P B x = 0) : projGradDir J P B x = 0 := by rw [projGradDir_def, h, smul_zero]
/-- Unit ambient norm of `projGradDir J P B x` when `projGrad J P B x ≠ 0`. -/
theorem norm_projGradDir_of_ne_zero {J : CoerciveObjective E} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {x : E} (h : projGrad J P B x ≠ 0) :
    ‖projGradDir J P B x‖ = 1 := by
  rw [projGradDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Computable adjoint stopping-criterion norm and stationarity equivalence on bounded `S`. -/
theorem stopping_norm_equivalence (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B ≥ 1, ∀ x ∈ S, ‖riemannianGrad J M B x‖ ≤ ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ∧
      ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ≤ K_B * ‖riemannianGrad J M B x‖ ∧
      ((feasibleProj P B x).adjoint (J.ambGrad x) = 0 ↔ riemannianGrad J M B x = 0) := by
  obtain ⟨K_B, _, hKB_one, hunif⟩ := uniform_norm_equivalences J hCoer hP hSf hSb
  refine ⟨K_B, hKB_one, fun x hxS ↦ ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, _, _⟩ := hunif x hxS; rw [h2] at h1 h3
  exact ⟨h1, h3, fun h0 ↦ norm_le_zero_iff.mp (by rw [h0, norm_zero] at h1; exact h1),
    fun h0 ↦ norm_le_zero_iff.mp (by rw [h0, norm_zero, mul_zero] at h3; exact h3)⟩

/-- Remark 7.1 (`rem:choose of dk`): on bounded feasible `S`, `projGradDir J P B x` has unit norm
and descent angle `1 / K_B^2` whenever `riemannianGrad J M B x ≠ 0`. -/
theorem exists_projGradDir_descent_bounds (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B ≥ 1, ∀ x ∈ S, riemannianGrad J M B x ≠ 0 →
      projGrad J P B x ≠ 0 ∧ projGradDir J P B x ∈ feasibleTangent M B x ∧
      ‖projGradDir J P B x‖ = 1 ∧ (1 / K_B ^ 2) * ‖riemannianGrad J M B x‖ ≤
        ⟪projGradDir J P B x, riemannianGrad J M B x⟫_ℝ := by
  obtain ⟨K_B, _, hKB_one, hunif⟩ := uniform_norm_equivalences J hCoer hP hSf hSb
  refine ⟨K_B, hKB_one, fun x hxS hg ↦ ?_⟩
  have hx := hSf hxS; obtain ⟨_, ⟨hle, _⟩, hangle⟩ := hunif x hxS
  have hG_ne : projGrad J P B x ≠ 0 :=
    fun h0 ↦ hg (norm_le_zero_iff.mp (by rw [h0, norm_zero] at hle; exact hle))
  refine ⟨hG_ne, projGradDir_mem J P B (mem_feasibleSet_iff.mp hx).1
    (hCoer.isCouplingInvertible x hx), norm_projGradDir_of_ne_zero hG_ne, ?_⟩
  rw [projGradDir_def, real_inner_smul_left]
  exact ((by field_simp : (1 / K_B ^ 2) * ‖riemannianGrad J M B x‖ = ‖projGrad J P B x‖⁻¹ *
    ((1 / K_B ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖))).trans_le
      (mul_le_mul_of_nonneg_left hangle (inv_nonneg.mpr (norm_nonneg _)))

/-- `projGradDir J P B x` satisfies `IsDescentDirectionAt` with `K_a = 1 / K_B^2` on `S`. -/
theorem isDescentDirectionAt_projGradDir (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B ≥ 1, ∀ x ∈ S, IsDescentDirectionAt J M B (1 / K_B ^ 2) x (projGradDir J P B x) := by
  obtain ⟨K_B, hKB_one, hbd⟩ := exists_projGradDir_descent_bounds J hCoer hP hSf hSb
  exact ⟨K_B, hKB_one, fun x hxS ↦ ⟨by positivity, projGradDir_mem J P B
    (mem_feasibleSet_iff.mp (hSf hxS)).1 (hCoer.isCouplingInvertible x (hSf hxS)),
    fun hg ↦ (hbd x hxS hg).2.2⟩⟩

/-- Feasibility and uniform Newton-derivative invertibility for evaluating `uniformRetract` along
`p = -(α • d)` with `0 ≤ α < uniformRetractRadius R P B S`. -/
theorem retraction_newton_step_spec (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) :
    ∃ K_L > 0, ∀ x ∈ S, ∀ d ∈ feasibleTangent M B x, ‖d‖ = 1 →
      ∀ α : ℝ, 0 ≤ α → α < uniformRetractRadius R P B S →
        let p := -(α • d); let δ := uniformCorrection R P B S x p
        B.op (R.retract x (p - P.proj x (B.op.adjoint δ))) = B.rhs ∧
        R.retract x (p - P.proj x (B.op.adjoint δ)) ∈ feasibleSet M B ∧
        (constraintPartialDeriv R P B x p δ).IsInvertible ∧
        ‖(constraintPartialDeriv R P B x p δ).inverse‖ ≤ 2 * K_L := by
  obtain ⟨_, _, K_L, hKL, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  refine ⟨K_L, hKL, fun x hxS d hd hd1 α hα0 hα_rad ↦ ?_⟩
  have hp_norm : ‖-(α • d)‖ < uniformRetractRadius R P B S := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hα0, hd1, mul_one]; exact hα_rad
  obtain ⟨_, _, hBeq, hmem, hinv, hinv_bd⟩ := (hspec x hxS).2.2.2.2.1 (-(α • d))
    (Submodule.neg_mem _ (Submodule.smul_mem _ α hd)) hp_norm
  rw [uniformRetract_def] at hBeq hmem; exact ⟨hBeq, hmem, hinv, hinv_bd⟩
end SearchDirectionAndStopping

section Backtracking
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E}

/-- Canonical smallest Armijo backtracking exponent, guarded to `0` when `⟪grad J^B(x), d⟫ ≤ 0`
or no finite backtracking exponent exists. -/
noncomputable def armijoBacktrackExponent (J : CoerciveObjective E) (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) (αbar_k ρ c : ℝ)
    (x d : E) : ℕ := by
  classical
  exact if h : 0 < ⟪riemannianGrad J M B x, d⟫_ℝ ∧
      ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d then Nat.find h.2 else 0

/-- Canonical Armijo backtracking step size `αbar_k * ρ ^ j`, guarded to `0` when
`⟪grad J^B(x), d⟫ ≤ 0` or no finite backtracking exponent exists. -/
noncomputable def armijoBacktrackStep (J : CoerciveObjective E) (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) (αbar_k ρ c : ℝ)
    (x d : E) : ℝ := by
  classical
  exact if 0 < ⟪riemannianGrad J M B x, d⟫_ℝ ∧
      ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d then
    αbar_k * ρ ^ armijoBacktrackExponent J R P B S αbar_k ρ c x d else 0

/-- Guard lemma: `armijoBacktrackExponent` vanishes when `⟪riemannianGrad J M B x, d⟫_ℝ ≤ 0`. -/
theorem armijoBacktrackExponent_eq_zero_of_nonpos {J : CoerciveObjective E}
    {R : GlobalRetraction M} {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {S : Set E}
    {αbar_k ρ c : ℝ} {x d : E} (h : ⟪riemannianGrad J M B x, d⟫_ℝ ≤ 0) :
    armijoBacktrackExponent J R P B S αbar_k ρ c x d = 0 := by
  classical
  dsimp only [armijoBacktrackExponent]; split_ifs with hg
  · exact absurd hg.1 (not_lt.mpr h)
  · rfl

/-- Guard lemma: `armijoBacktrackStep` vanishes when `⟪riemannianGrad J M B x, d⟫_ℝ ≤ 0`. -/
theorem armijoBacktrackStep_eq_zero_of_nonpos {J : CoerciveObjective E}
    {R : GlobalRetraction M} {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {S : Set E}
    {αbar_k ρ c : ℝ} {x d : E} (h : ⟪riemannianGrad J M B x, d⟫_ℝ ≤ 0) :
    armijoBacktrackStep J R P B S αbar_k ρ c x d = 0 := by
  classical
  dsimp only [armijoBacktrackStep]; split_ifs with hg
  · exact absurd hg.1 (not_lt.mpr h)
  · rfl

section BacktrackingLemmas
variable {J : CoerciveObjective E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
  {B : AffineConstraint E Y} {S : Set E}

/-- Second-order decrease estimate along `-(α • d)` for `α ∈ [0, Δ_RL]`. -/
theorem armijo_secondOrder_decrease {β_RL Δ_RL : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) {α : ℝ} (hα0 : 0 ≤ α) (hαΔ : α ≤ Δ_RL) :
    α * ⟪riemannianGrad J M B x, d⟫_ℝ - (β_RL / 2) * α ^ 2 ≤
      J.val x - J.val (uniformRetract R P B S x (-(α • d))) := by
  have hv_norm : ‖-(α • d)‖ = α := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hα0, hd1, mul_one]
  have hup := uniformPullback_quadratic_upper_of_radiallyLipschitz J R P B hSf hSb hCoer hP hR hRL
    hx (Submodule.neg_mem _ (Submodule.smul_mem _ α hd)) (by rw [hv_norm]; exact hαΔ)
  rw [hv_norm, inner_neg_right, real_inner_smul_right] at hup; linarith

/-- Any step size `0 ≤ α ≤ min Δ_RL (2 * (1 - c) / β_RL * ⟪grad J^B(x), d⟫)` satisfies Armijo. -/
theorem armijo_satisfied_of_le {β_RL Δ_RL c : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_le : α ≤ min Δ_RL (2 * (1 - c) / β_RL * ⟪riemannianGrad J M B x, d⟫_ℝ)) :
    ArmijoCondition J R P B S c x α d := by
  have hdec := armijo_secondOrder_decrease hSf hSb hCoer hP hR hRL hx hd hd1 hα0
    (hα_le.trans (min_le_left _ _))
  have hβpos := hRL.1
  have hquad : (β_RL / 2) * α ≤ (1 - c) * ⟪riemannianGrad J M B x, d⟫_ℝ :=
    (mul_le_mul_of_nonneg_left (hα_le.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp)
  have hquad2 : (β_RL / 2) * α ^ 2 ≤ (1 - c) * α * ⟪riemannianGrad J M B x, d⟫_ℝ :=
    (mul_le_mul_of_nonneg_left hquad hα0).trans_eq' (by ring) |>.trans_eq (by ring)
  rw [armijoCondition_def]; linarith

/-- Any nonnegative step size rejected by Armijo exceeds `min Δ_RL (...)`. -/
theorem armijo_rejected_gt {β_RL Δ_RL c : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hrej : ¬ ArmijoCondition J R P B S c x α d) :
    min Δ_RL (2 * (1 - c) / β_RL * ⟪riemannianGrad J M B x, d⟫_ℝ) < α :=
  not_le.mp fun h ↦ hrej (armijo_satisfied_of_le hSf hSb hCoer hP hR hRL hx hd hd1 hα0 h)

/-- Existence and minimality of a backtracking exponent `j : ℕ` for which `αbar_k * ρ ^ j`
satisfies the Armijo condition. -/
theorem exists_armijo_exponent {β_RL Δ_RL αbar_k ρ c : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) (hαbar : 0 < αbar_k)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hdesc : 0 < ⟪riemannianGrad J M B x, d⟫_ℝ) :
    ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d ∧
      ∀ m < j, ¬ ArmijoCondition J R P B S c x (αbar_k * ρ ^ m) d := by
  classical
  have hβpos := hRL.1; have h1c := sub_pos.mpr hc.2; have hρpos := hρ.1
  have htend : Tendsto (fun j : ℕ ↦ αbar_k * ρ ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρpos.le hρ.2)
  have hthresh : 0 < min Δ_RL (2 * (1 - c) / β_RL * ⟪riemannianGrad J M B x, d⟫_ℝ) :=
    lt_min hRL.2.1 (by positivity)
  obtain ⟨j₀, hj₀⟩ := (htend.eventually (Metric.ball_mem_nhds 0 hthresh)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj₀
  have hex : ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d :=
    ⟨j₀, armijo_satisfied_of_le hSf hSb hCoer hP hR hRL hx hd hd1 (by positivity) hj₀.le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

/-- Lower bound on an accepted step size `αbar_k * ρ ^ j` whose predecessors fail Armijo. -/
theorem armijo_step_lower_bound_of_smallest {β_RL Δ_RL αbar_k ρ c : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) (hαbar : 0 < αbar_k)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ}
    (hmin : ∀ m < j, ¬ ArmijoCondition J R P B S c x (αbar_k * ρ ^ m) d) :
    min αbar_k (min (ρ * Δ_RL)
      ((2 * ρ * (1 - c) / β_RL) * ⟪riemannianGrad J M B x, d⟫_ℝ)) ≤ αbar_k * ρ ^ j := by
  cases j with
  | zero => simp only [pow_zero, mul_one, min_le_left]
  | succ m =>
    have hgt := armijo_rejected_gt hSf hSb hCoer hP hR hRL hx hd hd1
      (mul_nonneg hαbar.le (pow_nonneg hρ.1.le m)) (hmin m (Nat.lt_succ_self m))
    calc min αbar_k (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * ⟪riemannianGrad J M B x, d⟫_ℝ))
      _ ≤ ρ * min Δ_RL (2 * (1 - c) / β_RL * ⟪riemannianGrad J M B x, d⟫_ℝ) := by
          rw [mul_min_of_nonneg _ _ hρ.1.le]
          exact (min_le_right _ _).trans
            (le_min (min_le_left _ _) ((min_le_right _ _).trans_eq (by ring)))
      _ ≤ ρ * (αbar_k * ρ ^ m) := mul_le_mul_of_nonneg_left hgt.le hρ.1.le
      _ = αbar_k * ρ ^ (m + 1) := by ring

/-- Complete specification of `armijoBacktrackStep` and `armijoBacktrackExponent` under positive
directional descent `0 < ⟪riemannianGrad J M B x, d⟫_ℝ`. -/
theorem armijoBacktrackStep_spec {β_RL Δ_RL αbar_k ρ c : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x d : E} (hx : x ∈ S)
    (hd : d ∈ feasibleTangent M B x) (hd1 : ‖d‖ = 1) (hαbar : 0 < αbar_k)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hdesc : 0 < ⟪riemannianGrad J M B x, d⟫_ℝ) :
    let j := armijoBacktrackExponent J R P B S αbar_k ρ c x d
    let α := armijoBacktrackStep J R P B S αbar_k ρ c x d
    α = αbar_k * ρ ^ j ∧ ArmijoCondition J R P B S c x α d ∧
    (∀ m < j, ¬ ArmijoCondition J R P B S c x (αbar_k * ρ ^ m) d) ∧ 0 < α ∧ α ≤ αbar_k ∧
    min αbar_k (min (ρ * Δ_RL)
      ((2 * ρ * (1 - c) / β_RL) * ⟪riemannianGrad J M B x, d⟫_ℝ)) ≤ α := by
  classical
  obtain ⟨j₀, hj₀, _⟩ := exists_armijo_exponent hSf hSb hCoer hP hR hRL hx hd hd1 hαbar hρ hc hdesc
  have hex : ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d := ⟨j₀, hj₀⟩
  have hcond : 0 < ⟪riemannianGrad J M B x, d⟫_ℝ ∧
      ∃ j : ℕ, ArmijoCondition J R P B S c x (αbar_k * ρ ^ j) d := ⟨hdesc, hex⟩
  have hj_eq : armijoBacktrackExponent J R P B S αbar_k ρ c x d = Nat.find hex := by
    dsimp only [armijoBacktrackExponent]; split_ifs; rfl
  have hα_eq : armijoBacktrackStep J R P B S αbar_k ρ c x d =
      αbar_k * ρ ^ armijoBacktrackExponent J R P B S αbar_k ρ c x d := by
    dsimp only [armijoBacktrackStep]; split_ifs; rfl
  have hmin : ∀ m < armijoBacktrackExponent J R P B S αbar_k ρ c x d,
      ¬ ArmijoCondition J R P B S c x (αbar_k * ρ ^ m) d :=
    fun m hm ↦ Nat.find_min hex (hj_eq ▸ hm)
  exact ⟨hα_eq, by rw [hα_eq, hj_eq]; exact Nat.find_spec hex, hmin,
    hα_eq ▸ mul_pos hαbar (pow_pos hρ.1 _),
    hα_eq ▸ mul_le_of_le_one_right hαbar.le (pow_le_one₀ hρ.1.le hρ.2.le),
    hα_eq ▸ armijo_step_lower_bound_of_smallest hSf hSb hCoer hP hR hRL hx hd hd1 hαbar hρ hmin⟩
end BacktrackingLemmas
end Backtracking

section AlgorithmAndConvergence
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sequence generated by the Riemannian backtracking line-search method (Algorithms 1 and 2),
with initial step sizes `αbar_k = min αbar Δ_RL` and stationary continuation `α k = 0`,
`x (k + 1) = x k` when `riemannianGrad J M B (x k) = 0`. -/
def IsLineSearchSequence (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x₀ : E) (αbar ρ c Δ_RL : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) : Prop :=
  x₀ ∈ feasibleSet M B ∧ 0 < αbar ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
    0 < Δ_RL ∧ x 0 = x₀ ∧ ∀ k : ℕ,
      (riemannianGrad J M B (x k) ≠ 0 → ∃ j : ℕ, α k = min αbar Δ_RL * ρ ^ j ∧
        ArmijoCondition J R P B (feasibleSublevel J M B x₀) c (x k) (α k) (d k) ∧
        (∀ m < j, ¬ ArmijoCondition J R P B (feasibleSublevel J M B x₀) c (x k)
          (min αbar Δ_RL * ρ ^ m) (d k)) ∧
        x (k + 1) = uniformRetract R P B (feasibleSublevel J M B x₀) (x k) (-(α k • d k))) ∧
      (riemannianGrad J M B (x k) = 0 → α k = 0 ∧ x (k + 1) = x k)
theorem isLineSearchSequence_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x₀ : E) (αbar ρ c Δ_RL : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) :
    IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α ↔
      x₀ ∈ feasibleSet M B ∧ 0 < αbar ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < Δ_RL ∧ x 0 = x₀ ∧ ∀ k : ℕ,
          (riemannianGrad J M B (x k) ≠ 0 → ∃ j : ℕ, α k = min αbar Δ_RL * ρ ^ j ∧
            ArmijoCondition J R P B (feasibleSublevel J M B x₀) c (x k) (α k) (d k) ∧
            (∀ m < j, ¬ ArmijoCondition J R P B (feasibleSublevel J M B x₀) c (x k)
              (min αbar Δ_RL * ρ ^ m) (d k)) ∧
            x (k + 1) = uniformRetract R P B (feasibleSublevel J M B x₀) (x k) (-(α k • d k))) ∧
          (riemannianGrad J M B (x k) = 0 → α k = 0 ∧ x (k + 1) = x k) := Iff.rfl

private theorem suffTerm_nonneg {αbar ρ c Δ_RL β_RL K_a g : ℝ} (hαbar : 0 < αbar)
    (hΔRL : 0 < Δ_RL) (hρ : 0 < ρ) (hc1 : 0 < 1 - c) (hc0 : 0 < c) (hβ : 0 < β_RL)
    (hKa : 0 < K_a) (hg : 0 ≤ g) :
    0 ≤ c * K_a * min (min αbar Δ_RL) (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * g)) *
      g :=
  mul_nonneg (mul_nonneg (mul_nonneg hc0.le hKa.le)
    (le_min (le_min hαbar.le hΔRL.le) (le_min (mul_nonneg hρ.le hΔRL.le) (by positivity)))) hg

section ConvergenceTheorems
variable {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M}
  {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {x₀ : E} {αbar ρ c Δ_RL β_RL K_a : ℝ}
  {x d : ℕ → E} {α : ℕ → ℝ}

private theorem iterate_mem_feasibleSublevel_of_mem (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, x k ∈ feasibleSublevel J M B x₀ → IsDescentDirectionAt J M B K_a (x k) (d k)) :
    ∀ k : ℕ, x k ∈ feasibleSublevel J M B x₀ ∧ J.val (x (k + 1)) ≤ J.val (x k) := by
  let S := feasibleSublevel J M B x₀
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B
    (feasibleSublevel_subset_feasibleSet J M B x₀) (isBounded_feasibleSublevel J M B x₀) hCoer hP hR
  obtain ⟨hx₀, hαbar, hρ, hc, hΔRL, hx0, hstep⟩ :=
    (isLineSearchSequence_def _ _ _ _ _ _ _ _ _ _ _ _).mp hLS
  have hnext : ∀ k : ℕ, x k ∈ S → x (k + 1) ∈ S ∧ J.val (x (k + 1)) ≤ J.val (x k) := fun k hxk ↦ by
    by_cases hg : riemannianGrad J M B (x k) = 0
    · obtain ⟨_, hxeq⟩ := (hstep k).2 hg; rw [hxeq]; exact ⟨hxk, le_rfl⟩
    · obtain ⟨j, hαk, hArm, _, hx_eq⟩ := (hstep k).1 hg
      obtain ⟨hKa, hd_mem, hd_ne⟩ := hdir k hxk; obtain ⟨hd1, hangle⟩ := hd_ne hg
      have hα_pos : 0 < α k := hαk ▸ mul_pos (lt_min hαbar hΔRL) (pow_pos hρ.1 j)
      have hv_rad : ‖-(α k • d k)‖ < uniformRetractRadius R P B S := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, hd1, mul_one]
        exact (hαk ▸ (mul_le_of_le_one_right (le_min hαbar.le hΔRL.le)
          (pow_le_one₀ hρ.1.le hρ.2.le)).trans (min_le_right _ _)).trans_lt hRL.2.2.1
      have hdec : J.val (x (k + 1)) ≤ J.val (x k) := by
        rw [armijoCondition_def, ← hx_eq] at hArm
        have hinner_nn : 0 ≤ ⟪riemannianGrad J M B (x k), d k⟫_ℝ := by
          rw [real_inner_comm]; exact (mul_nonneg hKa.le (norm_nonneg _)).trans hangle
        linarith [mul_nonneg (mul_nonneg hc.1.le hα_pos.le) hinner_nn]
      exact ⟨⟨hx_eq ▸ ((hspec (x k) hxk).2.2.2.2.1 _
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ hd_mem)) hv_rad).2.2.2.1,
        hdec.trans hxk.2⟩, hdec⟩
  have hmem : ∀ k : ℕ, x k ∈ S := fun k ↦ by
    induction k with
    | zero => rw [hx0]; exact self_mem_feasibleSublevel hx₀
    | succ k ih => exact (hnext k ih).1
  exact fun k ↦ ⟨hmem k, (hnext k (hmem k)).2⟩

/-- Sublevel invariance and objective monotonicity for a line-search sequence satisfying
`IsDescentDirectionAt`. -/
theorem iterate_mem_feasibleSublevel (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k)) (k : ℕ) :
    x k ∈ feasibleSublevel J M B x₀ ∧ J.val (x (k + 1)) ≤ J.val (x k) :=
  iterate_mem_feasibleSublevel_of_mem hCoer hP hR hRL hLS (fun k _ ↦ hdir k) k

/-- Along a line-search sequence satisfying `IsDescentDirectionAt`, `α k` equals
`armijoBacktrackStep`. -/
theorem IsLineSearchSequence.alpha_eq_armijoBacktrackStep
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k)) (k : ℕ) :
    α k = armijoBacktrackStep J R P B (feasibleSublevel J M B x₀) (min αbar Δ_RL) ρ c (x k)
      (d k) := by
  classical
  obtain ⟨_, _, _, _, _, _, hstep⟩ := (isLineSearchSequence_def _ _ _ _ _ _ _ _ _ _ _ _).mp hLS
  by_cases hg : riemannianGrad J M B (x k) = 0
  · rw [((hstep k).2 hg).1, armijoBacktrackStep_eq_zero_of_nonpos (by rw [hg, inner_zero_left])]
  · obtain ⟨j, hαk, hArm, hmin, _⟩ := (hstep k).1 hg
    obtain ⟨hKa, _, hd_ne⟩ := hdir k; obtain ⟨_, hangle⟩ := hd_ne hg
    have hinner : 0 < ⟪riemannianGrad J M B (x k), d k⟫_ℝ := by
      rw [real_inner_comm]; exact lt_of_lt_of_le (mul_pos hKa (norm_pos_iff.mpr hg)) hangle
    have hex : ∃ m : ℕ, ArmijoCondition J R P B (feasibleSublevel J M B x₀) c (x k)
        (min αbar Δ_RL * ρ ^ m) (d k) := ⟨j, hαk ▸ hArm⟩
    have hj_find : j = Nat.find hex := le_antisymm
      (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec hex)) (Nat.find_le (hαk ▸ hArm))
    have hcond : 0 < ⟪riemannianGrad J M B (x k), d k⟫_ℝ ∧ ∃ m : ℕ, ArmijoCondition J R P B
        (feasibleSublevel J M B x₀) c (x k) (min αbar Δ_RL * ρ ^ m) (d k) := ⟨hinner, hex⟩
    have hj_eq : armijoBacktrackExponent J R P B (feasibleSublevel J M B x₀) (min αbar Δ_RL) ρ c
        (x k) (d k) = j := by dsimp only [armijoBacktrackExponent]; split_ifs; exact hj_find.symm
    dsimp only [armijoBacktrackStep]; split_ifs; rw [hj_eq, hαk]

/-- Unguarded sufficient-decrease estimate (Lemma 7.1) holding at every iteration `k : ℕ`,
including stationary steps with `α k = 0`. -/
theorem armijo_sufficient_decrease_all (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k)) (k : ℕ) :
    0 ≤ α k ∧ (riemannianGrad J M B (x k) ≠ 0 → 0 < α k) ∧
    (riemannianGrad J M B (x k) = 0 → α k = 0) ∧
    c * K_a * min (min αbar Δ_RL)
      (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) *
      ‖riemannianGrad J M B (x k)‖ ≤ J.val (x k) - J.val (x (k + 1)) ∧
    J.val (x (k + 1)) ≤ J.val (x k) ∧ x k ∈ feasibleSublevel J M B x₀ := by
  obtain ⟨hxk, hmono⟩ := iterate_mem_feasibleSublevel hCoer hP hR hRL hLS hdir k
  obtain ⟨_, hαbar, hρ, hc, hΔRL, _, hstep⟩ :=
    (isLineSearchSequence_def _ _ _ _ _ _ _ _ _ _ _ _).mp hLS
  by_cases hg : riemannianGrad J M B (x k) = 0
  · obtain ⟨hα0, hxeq⟩ := (hstep k).2 hg
    exact ⟨hα0 ▸ le_rfl, fun h ↦ absurd hg h, fun _ ↦ hα0, by simp [hg, hxeq], hmono, hxk⟩
  · obtain ⟨j, hαk, hArm, hmin, hx_next⟩ := (hstep k).1 hg
    obtain ⟨hKa, hd_mem, hd_ne⟩ := hdir k; obtain ⟨hd1, hangle⟩ := hd_ne hg
    have hα_pos : 0 < α k := hαk ▸ mul_pos (lt_min hαbar hΔRL) (pow_pos hρ.1 j)
    have hα_lb := hαk ▸ armijo_step_lower_bound_of_smallest
      (feasibleSublevel_subset_feasibleSet J M B x₀) (isBounded_feasibleSublevel J M B x₀)
      hCoer hP hR hRL hxk hd_mem hd1 (lt_min hαbar hΔRL) hρ hmin
    have hβpos := hRL.1; have h1c := sub_pos.mpr hc.2; have hρpos := hρ.1
    have hinner_ge : K_a * ‖riemannianGrad J M B (x k)‖ ≤ ⟪riemannianGrad J M B (x k), d k⟫_ℝ := by
      rw [real_inner_comm]; exact hangle
    let m₁ := min (min αbar Δ_RL)
      (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖))
    have hm₁_le : m₁ ≤ α k := (le_min (min_le_left _ _) (le_min
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans
        ((min_le_right _ _).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinner_ge (by positivity)))))).trans hα_lb
    rw [armijoCondition_def, ← hx_next] at hArm
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hm₁_le hc.1.le) hinner_ge
      (mul_nonneg hKa.le (norm_nonneg _)) (mul_nonneg hc.1.le hα_pos.le)
    have hdec : c * K_a * m₁ * ‖riemannianGrad J M B (x k)‖ ≤ J.val (x k) - J.val (x (k + 1)) := by
      linarith [show c * K_a * m₁ * ‖riemannianGrad J M B (x k)‖ =
        c * m₁ * (K_a * ‖riemannianGrad J M B (x k)‖) by ring]
    exact ⟨hα_pos.le, fun _ ↦ hα_pos, fun h ↦ absurd h hg, hdec, hmono, hxk⟩

/-- Sufficient decrease (Lemma 7.1): at any non-stationary iteration `k`, `0 < α k`, the
sufficient-decrease bound holds, objective values are monotone, and `x k ∈ feasibleSublevel`. -/
theorem armijo_sufficient_decrease (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k))
    {k : ℕ} (hg : riemannianGrad J M B (x k) ≠ 0) :
    0 < α k ∧
    c * K_a * min (min αbar Δ_RL)
      (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) *
      ‖riemannianGrad J M B (x k)‖ ≤ J.val (x k) - J.val (x (k + 1)) ∧
    J.val (x (k + 1)) ≤ J.val (x k) ∧ x k ∈ feasibleSublevel J M B x₀ :=
  let h := armijo_sufficient_decrease_all hCoer hP hR hRL hLS hdir k
  ⟨h.2.1 hg, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Summability of the sufficient-decrease lower-bound series along a line-search sequence. -/
theorem summable_sufficientDecrease (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k)) :
    Summable (fun k : ℕ ↦ c * K_a * min (min αbar Δ_RL)
      (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) *
      ‖riemannianGrad J M B (x k)‖) := by
  obtain ⟨_, hαbar, hρ, hc, hΔRL, _, _⟩ :=
    (isLineSearchSequence_def _ _ _ _ _ _ _ _ _ _ _ _).mp hLS
  obtain ⟨J_low, hJ_low⟩ := J.bddBelow
  refine summable_of_sum_range_le (c := J.val (x 0) - J_low)
    (fun k ↦ suffTerm_nonneg hαbar hΔRL hρ.1 (sub_pos.mpr hc.2) hc.1 hRL.1 (hdir k).1
      (norm_nonneg (riemannianGrad J M B (x k)))) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, c * K_a * min (min αbar Δ_RL)
        (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) *
        ‖riemannianGrad J M B (x k)‖
      ≤ ∑ k ∈ Finset.range N, (J.val (x k) - J.val (x (k + 1))) := Finset.sum_le_sum fun k _ ↦
          (armijo_sufficient_decrease_all hCoer hP hR hRL hLS hdir k).2.2.2.1
    _ = J.val (x 0) - J.val (x N) := Finset.sum_range_sub' (fun k ↦ J.val (x k)) N
    _ ≤ J.val (x 0) - J_low := sub_le_sub_left (hJ_low (Set.mem_range_self (x N))) _

/-- Global first-order convergence (Theorem 7.1, general descent-direction form):
`‖riemannianGrad J M B (x k)‖ → 0`. -/
theorem tendsto_riemannianGrad_norm_zero_of_isDescentDirectionAt (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hdir : ∀ k : ℕ, IsDescentDirectionAt J M B K_a (x k) (d k)) :
    Tendsto (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) atTop (𝓝 0) := by
  obtain ⟨_, hαbar, hρ, hc, hΔRL, _, _⟩ :=
    (isLineSearchSequence_def _ _ _ _ _ _ _ _ _ _ _ _).mp hLS
  have hβpos := hRL.1; have h1c := sub_pos.mpr hc.2; have hρpos := hρ.1; have hKa := (hdir 0).1
  have htend := (summable_sufficientDecrease hCoer hP hR hRL hLS hdir).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε
  let η : ℝ := c * K_a * min (min αbar Δ_RL)
    (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ε)) * ε
  have hmin_pos : 0 < min (min αbar Δ_RL) (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ε)) :=
    lt_min (lt_min hαbar hΔRL) (lt_min (mul_pos hρpos hΔRL) (by positivity))
  obtain ⟨N, hN⟩ := htend η (mul_pos (mul_pos (mul_pos hc.1 hKa) hmin_pos) hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have huk_nn := suffTerm_nonneg hαbar hΔRL hρpos h1c hc.1 hβpos hKa
    (norm_nonneg (riemannianGrad J M B (x k)))
  have huk_lt := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg huk_nn] at huk_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra! hge
  have hm_le : min (min αbar Δ_RL) (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ε)) ≤
      min (min αbar Δ_RL)
        (min (ρ * Δ_RL) ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) :=
    le_min (min_le_left _ _) (le_min ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left hge (by positivity)))))
  have hη_le : η ≤ c * K_a * min (min αbar Δ_RL) (min (ρ * Δ_RL)
      ((2 * ρ * (1 - c) / β_RL) * K_a * ‖riemannianGrad J M B (x k)‖)) *
      ‖riemannianGrad J M B (x k)‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm_le (mul_nonneg hc.1.le hKa.le)) hge hε.le
      (mul_nonneg (mul_nonneg hc.1.le hKa.le) (hmin_pos.le.trans hm_le))
  linarith

/-- Global first-order convergence (Theorem 7.1) under Assumption 7.1. -/
theorem tendsto_riemannianGrad_norm_zero (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hAngle : IsDescentAngleCondition J M B K_a x d) :
    Tendsto (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) atTop (𝓝 0) :=
  tendsto_riemannianGrad_norm_zero_of_isDescentDirectionAt hCoer hP hR hRL hLS
    hAngle.isDescentDirectionAt

/-- Theorem 7.1 specialized to any line-search sequence using `d k = projGradDir J P B (x k)`. -/
theorem tendsto_riemannianGrad_norm_zero_of_projGradDir (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL)
    (hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α)
    (hd : ∀ k : ℕ, d k = projGradDir J P B (x k)) :
    (∀ k : ℕ, x k ∈ feasibleSublevel J M B x₀) ∧
    Tendsto (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) atTop (𝓝 0) := by
  obtain ⟨K_B, _, hdesc⟩ := isDescentDirectionAt_projGradDir J hCoer hP
    (feasibleSublevel_subset_feasibleSet J M B x₀) (isBounded_feasibleSublevel J M B x₀)
  have hdir_mem : ∀ k : ℕ, x k ∈ feasibleSublevel J M B x₀ →
      IsDescentDirectionAt J M B (1 / K_B ^ 2) (x k) (d k) := fun k hxk ↦ hd k ▸ hdesc (x k) hxk
  have hmem := iterate_mem_feasibleSublevel_of_mem hCoer hP hR hRL hLS hdir_mem
  exact ⟨fun k ↦ (hmem k).1, tendsto_riemannianGrad_norm_zero_of_isDescentDirectionAt hCoer hP hR
    hRL hLS fun k ↦ hdir_mem k (hmem k).1⟩
end ConvergenceTheorems

/-- Constructive existence and convergence of a projected-gradient line-search sequence starting
from any feasible point `x₀ ∈ feasibleSet M B`. -/
theorem exists_projGrad_lineSearch_sequence {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) {x₀ : E} (hx₀ : x₀ ∈ feasibleSet M B)
    {αbar ρ c : ℝ} (hαbar : 0 < αbar) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Δ_RL > 0, ∃ β_RL > 0, ∃ K_B ≥ 1, ∃ x d : ℕ → E, ∃ α : ℕ → ℝ,
      IsRadiallyLipschitzC1 J R P B (feasibleSublevel J M B x₀) β_RL Δ_RL ∧
      IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α ∧
      (∀ k : ℕ, IsDescentDirectionAt J M B (1 / K_B ^ 2) (x k) (d k)) ∧
      ((∀ k : ℕ, riemannianGrad J M B (x k) ≠ 0) →
        IsDescentAngleCondition J M B (1 / K_B ^ 2) x d) ∧
      (∀ k : ℕ, x k ∈ feasibleSublevel J M B x₀) ∧ (∀ k : ℕ, d k = projGradDir J P B (x k)) ∧
      Tendsto (fun k : ℕ ↦ ‖riemannianGrad J M B (x k)‖) atTop (𝓝 0) := by
  classical
  let S := feasibleSublevel J M B x₀
  have hSf := feasibleSublevel_subset_feasibleSet J M B x₀
  have hSb := isBounded_feasibleSublevel J M B x₀
  obtain ⟨β_RL, hβRL, hRL⟩ := exists_isRadiallyLipschitzC1 J R P B hSf hSb hCoer hP hR
  let Δ_RL := uniformRetractRadius R P B S / 2; have hΔRL : 0 < Δ_RL := hRL.2.1
  obtain ⟨K_B, hKB_one, hdesc⟩ := isDescentDirectionAt_projGradDir J hCoer hP hSf hSb
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  let αbar_k := min αbar Δ_RL; have hαbar_k : 0 < αbar_k := lt_min hαbar hΔRL
  let dir : E → E := projGradDir J P B
  let stepα : E → ℝ := fun z ↦ armijoBacktrackStep J R P B S αbar_k ρ c z (dir z)
  let step : E → E := fun z ↦
    if riemannianGrad J M B z = 0 then z else uniformRetract R P B S z (-(stepα z • dir z))
  let x : ℕ → E := fun k ↦ Nat.iterate step k x₀
  let d : ℕ → E := fun k ↦ dir (x k)
  let α : ℕ → ℝ := fun k ↦ if riemannianGrad J M B (x k) = 0 then 0 else stepα (x k)
  have hstep_mem : ∀ z ∈ S, step z ∈ S := fun z hzS ↦ by
    by_cases hg : riemannianGrad J M B z = 0
    · simp only [step, hg, ↓reduceIte]; exact hzS
    · obtain ⟨hKa, hd_mem, hd_ne⟩ := hdesc z hzS; obtain ⟨hd1, hangle⟩ := hd_ne hg
      have hinner : 0 < ⟪riemannianGrad J M B z, dir z⟫_ℝ := by
        rw [real_inner_comm]; exact lt_of_lt_of_le (mul_pos hKa (norm_pos_iff.mpr hg)) hangle
      obtain ⟨_, hArm, _, hα_pos, hα_le, _⟩ :=
        armijoBacktrackStep_spec hSf hSb hCoer hP hR hRL hzS hd_mem hd1 hαbar_k hρ hc hinner
      have hα_rad : ‖-(stepα z • dir z)‖ < uniformRetractRadius R P B S := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, hd1, mul_one]
        exact (hα_le.trans (min_le_right _ _)).trans_lt hRL.2.2.1
      have hstep_eq : step z = uniformRetract R P B S z (-(stepα z • dir z)) := by
        simp only [step, hg, ↓reduceIte]
      have hz_val : J.val (step z) ≤ J.val z := by
        rw [armijoCondition_def] at hArm; rw [hstep_eq]
        linarith [mul_nonneg (mul_nonneg hc.1.le hα_pos.le) hinner.le]
      exact ⟨hstep_eq ▸ ((hspec z hzS).2.2.2.2.1 _
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ hd_mem)) hα_rad).2.2.2.1,
        hz_val.trans hzS.2⟩
  have hx_mem : ∀ k : ℕ, x k ∈ S := fun k ↦ by
    induction k with
    | zero => exact self_mem_feasibleSublevel hx₀
    | succ k ih => simpa only [x, Function.iterate_succ_apply'] using hstep_mem (x k) ih
  have hLS : IsLineSearchSequence J R P B x₀ αbar ρ c Δ_RL x d α := by
    refine ⟨hx₀, hαbar, hρ, hc, hΔRL, rfl, fun k ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩⟩
    · obtain ⟨hKa, hd_mem, hd_ne⟩ := hdesc (x k) (hx_mem k); obtain ⟨hd1, hangle⟩ := hd_ne hg
      have hinner : 0 < ⟪riemannianGrad J M B (x k), d k⟫_ℝ := by
        rw [real_inner_comm]; exact lt_of_lt_of_le (mul_pos hKa (norm_pos_iff.mpr hg)) hangle
      obtain ⟨hα_eq, hArm, hmin, _⟩ := armijoBacktrackStep_spec hSf hSb hCoer hP hR hRL
        (hx_mem k) hd_mem hd1 hαbar_k hρ hc hinner
      have hα_k_eq : α k = stepα (x k) := by simp only [α, hg, ↓reduceIte]
      have hx_succ : x (k + 1) = uniformRetract R P B S (x k) (-(α k • d k)) := by
        rw [show x (k + 1) = step (x k) from Function.iterate_succ_apply' step k x₀]
        simp only [step, hg, ↓reduceIte, hα_k_eq]; rfl
      exact ⟨armijoBacktrackExponent J R P B S αbar_k ρ c (x k) (d k), hα_k_eq.trans hα_eq,
        hα_k_eq.symm ▸ hArm, hmin, hx_succ⟩
    · refine ⟨by simp only [α, hg, ↓reduceIte], ?_⟩
      rw [show x (k + 1) = step (x k) from Function.iterate_succ_apply' step k x₀]
      simp only [step, hg, ↓reduceIte]
  have hdir : ∀ k : ℕ, IsDescentDirectionAt J M B (1 / K_B ^ 2) (x k) (d k) :=
    fun k ↦ hdesc (x k) (hx_mem k)
  exact ⟨Δ_RL, hΔRL, β_RL, hβRL, K_B, hKB_one, x, d, α, hRL, hLS, hdir,
    fun hne ↦ ⟨(hdir 0).1, fun k ↦ ⟨(hdir k).2.1, (hdir k).2.2 (hne k)⟩⟩,
    hx_mem, fun _ ↦ rfl,
    tendsto_riemannianGrad_norm_zero_of_isDescentDirectionAt hCoer hP hR hRL hLS hdir⟩

end AlgorithmAndConvergence
end Papers.arxiv_2607_10861
