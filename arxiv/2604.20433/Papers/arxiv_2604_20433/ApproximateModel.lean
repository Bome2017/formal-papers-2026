module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.SymmetryAndAdmissible
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximate-Model Reward Transformations and Robust Normalization

Formalization of Section 6.1 (`subsec:section_3A`) and the deterministic robust-normalization
results of Section 6.2 (`subsec:section_3B`) of Baroncini, Gharesifard, and Notarstefano
(`arXiv:2604.20433`):

1. Policy-value perturbation identity `policyValue_rewardTransform_perturbed`
   (`prop:modified_transformation`) for reward transformations executed under an approximate
   transition model `fhat`.
2. Euclidean `ℓ²` operator-norm bounds `l2_opNorm_policyMatrix_le`,
   `l2_opNorm_inv_one_sub_smul_policyTransMatrix_le` (via Varah's `ℓ_∞` bound from
   `PaperLib.LinearAlgebra.Matrix.DiagDominant`), and the `ℓ²` deviation bound
   `norm_policyValue_rewardTransform_perturbed_sub_le`.
3. Largest model-invariant admissible set `modelInvariantSet` ($\mathcal{F}^I(r)$),
   characterization `modelInvariantSet_eq_iInter_admissibleSet` (`th:largest_invariant_set`),
   closedness, convexity, compactness, and membership `hmax_mem_modelInvariantSet`.
4. Closed-loop perturbed trajectory `perturbedTraj`, robust normalization condition
   `IsRobustNormalizing`, `sufficient_condition_for_robust_normalization`
   (`th:sufficient_condition_for_robust_normalization`), `full_feedback_is_robust`
   (`cor:full_feedback_is_robust`), and geometric input decay `norm_perturbedTraj_input_le`
   (`lem:geometric_input_convergence`).

## Source correspondence

- `main_on_rb_methods.tex`, Section 6.1 and Section 6.2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set

namespace Papers.arxiv_2604_20433

section PerturbedValueBounds

open scoped Matrix.Norms.L2Operator

/-- Proposition `prop:modified_transformation`: applying an advantage-preserving reward
transformation `rewardTransform proj fhat γ δ r` computed with an approximate transition model
`fhat` shifts the policy value functions of the true model `f` by `-δ` plus a model-mismatch
term `γ • ((1 - γ • F_{f, π})⁻¹ *ᵥ ((F_{fhat, π} - F_{f, π}) *ᵥ δ))`. -/
theorem policyValue_rewardTransform_perturbed {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) (f fhat : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (δ : X → ℝ) (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ (rewardTransform proj fhat γ δ r) π =
      policyValue proj f hγ₀ hγ₁ r π - δ +
        γ • ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ
          ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ)) := by
  let A : Matrix X X ℝ := 1 - γ • policyTransMatrix f π
  have hpb : pullbackReward (rewardTransform proj fhat γ δ r) π =
      pullbackReward r π + (γ • policyTransMatrix fhat π - 1) *ᵥ δ := by
    ext x
    simp only [pullbackReward_apply, rewardTransform_apply, π.proj_coe, Pi.add_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hmul : (policyTransMatrix fhat π *ᵥ δ) x =
        ∑ z : X, (fhat (π x) z).toReal * δ z := by
      simp [Matrix.mulVec, dotProduct, policyTransMatrix_apply]
    rw [hmul]
    ring
  have hunit : IsUnit A := isUnit_one_sub_smul_policyTransMatrix f π hγ₀ hγ₁
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hmat : A⁻¹ * (γ • policyTransMatrix fhat π - 1) =
      -1 + γ • (A⁻¹ * (policyTransMatrix fhat π - policyTransMatrix f π)) := by
    have hmul : A * (-1 + γ • (A⁻¹ * (policyTransMatrix fhat π - policyTransMatrix f π))) =
        γ • policyTransMatrix fhat π - 1 := by
      calc A * (-1 + γ • (A⁻¹ * (policyTransMatrix fhat π - policyTransMatrix f π)))
          = -A + γ • ((A * A⁻¹) * (policyTransMatrix fhat π - policyTransMatrix f π)) := by
            rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_smul,
              Matrix.mul_assoc]
        _ = -(1 - γ • policyTransMatrix f π) +
              γ • (policyTransMatrix fhat π - policyTransMatrix f π) := by
            rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
        _ = γ • policyTransMatrix fhat π - 1 := by
            rw [smul_sub]
            abel
    calc A⁻¹ * (γ • policyTransMatrix fhat π - 1)
        = (A⁻¹ * A) * (-1 + γ • (A⁻¹ * (policyTransMatrix fhat π - policyTransMatrix f π))) := by
          rw [← hmul, Matrix.mul_assoc]
      _ = -1 + γ • (A⁻¹ * (policyTransMatrix fhat π - policyTransMatrix f π)) := by
          rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  rw [policyValue_eq_inv_mulVec f hγ₀ hγ₁ (rewardTransform proj fhat γ δ r) π, hpb,
    Matrix.mulVec_add, ← policyValue_eq_inv_mulVec f hγ₀ hγ₁ r π]
  change policyValue proj f hγ₀ hγ₁ r π + A⁻¹ *ᵥ ((γ • policyTransMatrix fhat π - 1) *ᵥ δ) =
    policyValue proj f hγ₀ hγ₁ r π - δ +
      γ • (A⁻¹ *ᵥ ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ))
  rw [Matrix.mulVec_mulVec, hmat, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  abel

private lemma norm_toLp_two_le_sqrt_card_mul_norm {X : Type*} [Fintype X] (v : X → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card X) * ‖v‖ := by
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card X) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ x : X, ‖WithLp.toLp 2 v x‖ ^ 2
      = ∑ x : X, ‖v x‖ ^ 2 := rfl
    _ ≤ ∑ _x : X, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v x) 2
    _ = (Fintype.card X : ℝ) * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma norm_le_norm_toLp_two {X : Type*} [Fintype X] (v : X → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦
    PiLp.norm_apply_le (WithLp.toLp 2 v) x

private lemma norm_toLp_two_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  simpa only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp] using
    A.l2_opNorm_mulVec (WithLp.toLp 2 v)

private lemma policyTransMatrix_sub_eq_policyMatrix_mul {X U : Type*} [Fintype U]
    {proj : U → X} (f fhat : U → PMF X) (π : Policy proj) :
    policyTransMatrix fhat π - policyTransMatrix f π =
      policyMatrix π * (transMatrix fhat - transMatrix f) := by
  classical
  ext x z
  rw [Matrix.sub_apply, policyTransMatrix_apply, policyTransMatrix_apply, Matrix.mul_apply]
  symm
  rw [Finset.sum_eq_single (π x)]
  · simp [policyMatrix_apply, transMatrix_apply]
  · intro u _ hu
    simp [policyMatrix_apply, hu.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (π x)) hmem

/-- The policy indicator matrix `Π_π ∈ ℝ^{X × U}` has Euclidean `ℓ²` operator norm at most
`1` (and equals `1` when `X` is nonempty). -/
theorem l2_opNorm_policyMatrix_le {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]
    {proj : U → X} (π : Policy proj) :
    ‖policyMatrix π‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinj : Function.Injective (fun x : X ↦ π x) := by
    intro x₁ x₂ h
    simpa [π.proj_coe] using congrArg proj h
  have hcoe : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := X) (n := U)).trans
      LinearMap.toContinuousLinearMap) (policyMatrix π) w =
      WithLp.toLp 2 (policyMatrix π *ᵥ w.ofLp) := rfl
  rw [hcoe, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ x : X, ‖WithLp.toLp 2 (policyMatrix π *ᵥ w.ofLp) x‖ ^ 2 =
      ∑ x : X, ‖w (π x)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PiLp.toLp_apply, policyMatrix_mulVec]
  rw [hsum]
  calc ∑ x : X, ‖w (π x)‖ ^ 2
      = ∑ u ∈ Finset.univ.image (fun x : X ↦ π x), ‖w u‖ ^ 2 :=
        (Finset.sum_image (f := fun u : U ↦ ‖w u‖ ^ 2) fun x _ y _ h ↦ hinj h).symm
    _ ≤ ∑ u : U, ‖w u‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun u ↦ sq_nonneg ‖w u‖

/-- When the state space `X` is nonempty, the policy indicator matrix `Π_π` has Euclidean `ℓ²`
operator norm equal to `1`. -/
theorem l2_opNorm_policyMatrix_eq_one {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]
    [Nonempty X] {proj : U → X} (π : Policy proj) :
    ‖policyMatrix π‖ = 1 := by
  refine le_antisymm (l2_opNorm_policyMatrix_le π) ?_
  let x₀ : X := Classical.arbitrary X
  let e : EuclideanSpace ℝ U := PiLp.single 2 (π x₀) (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hy_apply : WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp) x₀ = 1 := by
    rw [PiLp.toLp_apply, policyMatrix_mulVec]
    change e (π x₀) = 1
    simp [e, PiLp.single_eq_same]
  have hle : 1 ≤ ‖WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp)‖ := by
    calc (1 : ℝ) = ‖WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp) x₀‖ := by
          rw [hy_apply, norm_one]
      _ ≤ ‖WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp)‖ :=
          PiLp.norm_apply_le (WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp)) x₀
  have hmul : ‖WithLp.toLp 2 (policyMatrix π *ᵥ e.ofLp)‖ ≤ ‖policyMatrix π‖ * ‖e‖ := by
    simpa only [WithLp.toLp_ofLp] using norm_toLp_two_mulVec_le (policyMatrix π) e.ofLp
  rw [he, mul_one] at hmul
  exact hle.trans hmul

/-- Euclidean `ℓ²` operator norm bound `‖(1 - γ F_{f, π})⁻¹‖₂ ≤ √|X| / (1 - γ)`, proved via
Varah's `ℓ_∞` bound (`Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin`). -/
theorem l2_opNorm_inv_one_sub_smul_policyTransMatrix_le {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] {proj : U → X} (f : U → PMF X) (π : Policy proj) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    ‖(1 - γ • policyTransMatrix f π)⁻¹‖ ≤ Real.sqrt (Fintype.card X) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card X) / (1 - γ) :=
    div_nonneg (Real.sqrt_nonneg _) h1γ.le
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun y ↦ ?_
  have hcoe : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := X) (n := X)).trans
      LinearMap.toContinuousLinearMap) ((1 - γ • policyTransMatrix f π)⁻¹) y =
      WithLp.toLp 2 ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ y.ofLp) := rfl
  have hvarah : ‖(1 - γ • policyTransMatrix f π)⁻¹ *ᵥ y.ofLp‖ ≤ (1 - γ)⁻¹ * ‖y.ofLp‖ :=
    Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin h1γ
      (rowDomMargin_one_sub_smul_rowStochastic (policyTransMatrix_mem_rowStochastic f π)
        hγ₀ hγ₁)
      y.ofLp
  have hy : ‖y.ofLp‖ ≤ ‖y‖ := by
    simpa only [WithLp.toLp_ofLp] using norm_le_norm_toLp_two y.ofLp
  rw [hcoe]
  calc ‖WithLp.toLp 2 ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ y.ofLp)‖
      ≤ Real.sqrt (Fintype.card X) * ‖(1 - γ • policyTransMatrix f π)⁻¹ *ᵥ y.ofLp‖ :=
        norm_toLp_two_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt (Fintype.card X) * ((1 - γ)⁻¹ * ‖y.ofLp‖) :=
        mul_le_mul_of_nonneg_left hvarah (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card X) * ((1 - γ)⁻¹ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr h1γ.le))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (Fintype.card X) / (1 - γ)) * ‖y‖ := by
        rw [div_eq_mul_inv, mul_assoc]

/-- Section 6.1 `ℓ²` deviation bound: the Euclidean deviation between the policy value under the
approximate-model transformation `rewardTransform proj fhat γ δ r` and the exact-model shift
`v_{π, r} - δ` is bounded by
`‖transMatrix fhat - transMatrix f‖₂ * √|X| * (γ / (1 - γ)) * ‖δ‖₂`. -/
theorem norm_policyValue_rewardTransform_perturbed_sub_le {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) (f fhat : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (δ : X → ℝ) (r : U → ℝ) (π : Policy proj) :
    ‖WithLp.toLp 2 (policyValue proj f hγ₀ hγ₁ (rewardTransform proj fhat γ δ r) π -
      (policyValue proj f hγ₀ hγ₁ r π - δ))‖ ≤
      ‖transMatrix fhat - transMatrix f‖ * Real.sqrt (Fintype.card X) * (γ / (1 - γ)) *
        ‖WithLp.toLp 2 δ‖ := by
  classical
  have hpert := congrArg (· - (policyValue proj f hγ₀ hγ₁ r π - δ))
    (policyValue_rewardTransform_perturbed proj f fhat hγ₀ hγ₁ δ r π)
  simp only [add_sub_cancel_left] at hpert
  rw [hpert]
  have hsmul : WithLp.toLp 2 (γ • ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ
      ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ))) =
      γ • WithLp.toLp 2 ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ
        ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ)) := rfl
  rw [hsmul, norm_smul, Real.norm_of_nonneg hγ₀]
  let Ainv : Matrix X X ℝ := (1 - γ • policyTransMatrix f π)⁻¹
  let dF : Matrix U X ℝ := transMatrix fhat - transMatrix f
  have hstep1 : ‖WithLp.toLp 2 (Ainv *ᵥ
      ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ))‖ ≤
      ‖Ainv‖ * ‖WithLp.toLp 2 ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ)‖ :=
    norm_toLp_two_mulVec_le Ainv _
  have hstep2 : ‖WithLp.toLp 2 ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ)‖ ≤
      ‖dF‖ * ‖WithLp.toLp 2 δ‖ := by
    rw [policyTransMatrix_sub_eq_policyMatrix_mul f fhat π, ← Matrix.mulVec_mulVec]
    have h1 := norm_toLp_two_mulVec_le (policyMatrix π) (dF *ᵥ δ)
    have h2 := norm_toLp_two_mulVec_le dF δ
    have hpi : ‖policyMatrix π‖ ≤ 1 := l2_opNorm_policyMatrix_le π
    calc ‖WithLp.toLp 2 (policyMatrix π *ᵥ (dF *ᵥ δ))‖
        ≤ ‖policyMatrix π‖ * ‖WithLp.toLp 2 (dF *ᵥ δ)‖ := h1
      _ ≤ 1 * ‖WithLp.toLp 2 (dF *ᵥ δ)‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (dF *ᵥ δ)‖ := one_mul _
      _ ≤ ‖dF‖ * ‖WithLp.toLp 2 δ‖ := h2
  have hAinv : ‖Ainv‖ ≤ Real.sqrt (Fintype.card X) / (1 - γ) :=
    l2_opNorm_inv_one_sub_smul_policyTransMatrix_le f π hγ₀ hγ₁
  have hcomb : ‖WithLp.toLp 2 (Ainv *ᵥ
      ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ))‖ ≤
      (Real.sqrt (Fintype.card X) / (1 - γ)) * (‖dF‖ * ‖WithLp.toLp 2 δ‖) :=
    hstep1.trans (mul_le_mul hAinv hstep2 (norm_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hγ₁).le))
  calc γ * ‖WithLp.toLp 2 (Ainv *ᵥ
        ((policyTransMatrix fhat π - policyTransMatrix f π) *ᵥ δ))‖
      ≤ γ * ((Real.sqrt (Fintype.card X) / (1 - γ)) * (‖dF‖ * ‖WithLp.toLp 2 δ‖)) :=
        mul_le_mul_of_nonneg_left hcomb hγ₀
    _ = ‖dF‖ * Real.sqrt (Fintype.card X) * (γ / (1 - γ)) * ‖WithLp.toLp 2 δ‖ := by
        ring

end PerturbedValueBounds

section ModelInvariantSet

/-- Largest model-invariant admissible set `ℱ^I(r)` (`th:largest_invariant_set`):
the set of shifts `δ : X → ℝ` satisfying `δ x ≤ 0` for all `x` and `r u + γ * δ y ≤ δ (proj u)`
for all `u : U` and `y : X`. -/
def modelInvariantSet {X U : Type*} (proj : U → X) (γ : ℝ) (r : U → ℝ) : Set (X → ℝ) :=
  {δ : X → ℝ | (∀ x : X, δ x ≤ 0) ∧ ∀ (u : U) (y : X), r u + γ * δ y ≤ δ (proj u)}

lemma modelInvariantSet_def {X U : Type*} (proj : U → X) (γ : ℝ) (r : U → ℝ) :
    modelInvariantSet proj γ r =
      {δ : X → ℝ | (∀ x : X, δ x ≤ 0) ∧ ∀ (u : U) (y : X), r u + γ * δ y ≤ δ (proj u)} :=
  (rfl)

@[simp]
lemma mem_modelInvariantSet_iff {X U : Type*} (proj : U → X) (γ : ℝ) (r : U → ℝ) (δ : X → ℝ) :
    δ ∈ modelInvariantSet proj γ r ↔
      (∀ x : X, δ x ≤ 0) ∧ ∀ (u : U) (y : X), r u + γ * δ y ≤ δ (proj u) :=
  Iff.rfl

lemma zero_mem_modelInvariantSet {X U : Type*} (proj : U → X) (γ : ℝ) {r : U → ℝ}
    (hr : ∀ u : U, r u ≤ 0) :
    (0 : X → ℝ) ∈ modelInvariantSet proj γ r :=
  ⟨fun _ ↦ le_rfl, fun u _ ↦ by simpa using hr u⟩

lemma modelInvariantSet_nonempty {X U : Type*} (proj : U → X) (γ : ℝ) {r : U → ℝ}
    (hr : ∀ u : U, r u ≤ 0) :
    (modelInvariantSet proj γ r).Nonempty :=
  ⟨0, zero_mem_modelInvariantSet proj γ hr⟩

lemma isClosed_modelInvariantSet {X U : Type*} (proj : U → X) (γ : ℝ) (r : U → ℝ) :
    IsClosed (modelInvariantSet proj γ r) := by
  have heq : modelInvariantSet proj γ r =
      (⋂ x : X, {δ : X → ℝ | δ x ≤ 0}) ∩
        ⋂ (u : U) (y : X), {δ : X → ℝ | r u + γ * δ y ≤ δ (proj u)} := by
    ext δ
    simp [mem_modelInvariantSet_iff]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_le (continuous_apply x) continuous_const)
    (isClosed_iInter fun u ↦ isClosed_iInter fun y ↦ ?_)
  exact isClosed_le (continuous_const.add (continuous_const.mul (continuous_apply y)))
    (continuous_apply (proj u))

lemma convex_modelInvariantSet {X U : Type*} (proj : U → X) (γ : ℝ) (r : U → ℝ) :
    Convex ℝ (modelInvariantSet proj γ r) := by
  intro δ₁ h₁ δ₂ h₂ a b ha hb hab
  rw [mem_modelInvariantSet_iff] at h₁ h₂ ⊢
  refine ⟨fun x ↦ ?_, fun u y ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.1 x, h₂.1 x]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hr : r u = a * r u + b * r u := by rw [← add_mul, hab, one_mul]
    have h₁u := h₁.2 u y
    have h₂u := h₂.2 u y
    nlinarith

lemma rewardTransform_nonpos_of_mem_modelInvariantSet {X U : Type*} [Fintype X] {proj : U → X}
    (f : U → PMF X) {γ : ℝ} {r : U → ℝ} {δ : X → ℝ} (hδ : δ ∈ modelInvariantSet proj γ r)
    (u : U) :
    rewardTransform proj f γ δ r u ≤ 0 := by
  rw [rewardTransform_apply]
  have hsum : ∑ y : X, (f u y).toReal = 1 := by
    simpa only [transMatrix_apply] using transMatrix_row_sum f u
  have hrew : r u + γ * ∑ y : X, (f u y).toReal * δ y - δ (proj u) =
      (∑ y : X, (f u y).toReal * (r u + γ * δ y)) - δ (proj u) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]
    refine congrArg (· - δ (proj u)) (congrArg (r u + ·) (Finset.sum_congr rfl fun y _ ↦ ?_))
    ring
  rw [hrew]
  have hle : ∑ y : X, (f u y).toReal * (r u + γ * δ y) ≤
      ∑ y : X, (f u y).toReal * δ (proj u) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((mem_modelInvariantSet_iff proj γ r δ).mp hδ |>.2 u y)
      ENNReal.toReal_nonneg
  have hbound : ∑ y : X, (f u y).toReal * δ (proj u) = δ (proj u) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

lemma modelInvariantSet_subset_admissibleSet {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u : U, r u ≤ 0) :
    modelInvariantSet proj γ r ⊆ admissibleSet proj f hγ₀ hγ₁ r := by
  intro δ hδ
  rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hr]
  refine ⟨fun x ↦ ((mem_modelInvariantSet_iff proj γ r δ).mp hδ).1 x, fun u ↦ ?_⟩
  exact rewardTransform_nonpos_of_mem_modelInvariantSet f hδ u

/-- Theorem `th:largest_invariant_set` part 1: for any nonpositive reward `r` and `γ ∈ [0, 1)`,
`modelInvariantSet proj γ r` equals the intersection of `admissibleSet proj f hγ₀ hγ₁ r` over
all transition models `f : U → PMF X`. -/
theorem modelInvariantSet_eq_iInter_admissibleSet {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u : U, r u ≤ 0) :
    modelInvariantSet proj γ r = ⋂ f : U → PMF X, admissibleSet proj f hγ₀ hγ₁ r := by
  apply le_antisymm
  · exact le_iInf fun f ↦ modelInvariantSet_subset_admissibleSet proj f hγ₀ hγ₁ hr
  · intro δ hδ
    rw [mem_iInter] at hδ
    rw [mem_modelInvariantSet_iff]
    rcases isEmpty_or_nonempty X with hEmpty | hNonempty
    · refine ⟨fun x ↦ IsEmpty.elim hEmpty x, fun u ↦ IsEmpty.elim hEmpty (proj u)⟩
    · refine ⟨fun x ↦ ?_, fun u y ↦ ?_⟩
      · let f₀ : U → PMF X := fun _ ↦ PMF.pure (Classical.arbitrary X)
        have h0 := hδ f₀
        rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f₀ hγ₀ hγ₁ hr] at h0
        exact h0.1 x
      · let fy : U → PMF X := fun _ ↦ PMF.pure y
        have hy := hδ fy
        rw [admissibleSet_eq_nonpos_and_transform_nonpos proj fy hγ₀ hγ₁ hr] at hy
        have htr := hy.2 u
        rw [rewardTransform_apply] at htr
        have hsum : ∑ z : X, (PMF.pure y z).toReal * δ z = δ y := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hz
            simp [PMF.pure_apply, hz]
          · intro hmem
            exact absurd (Finset.mem_univ y) hmem
        rw [show (∑ z : X, (fy u z).toReal * δ z) = δ y from hsum] at htr
        linarith

/-- Theorem `th:largest_invariant_set` part 2: for `0 ≤ γ` and `r ≤ 0`, the fiber-maximum output
map `hmax proj r` belongs to `modelInvariantSet proj γ r`. -/
theorem hmax_mem_modelInvariantSet {X U : Type*} [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] {γ : ℝ} (hγ₀ : 0 ≤ γ) {r : U → ℝ}
    (hr : ∀ u : U, r u ≤ 0) :
    hmax proj r ∈ modelInvariantSet proj γ r := by
  rw [mem_modelInvariantSet_iff]
  have hnonpos : ∀ x : X, hmax proj r x ≤ 0 := (hmax_nonpos_iff proj r).mpr hr
  refine ⟨hnonpos, fun u y ↦ ?_⟩
  have hgy : γ * hmax proj r y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ₀ (hnonpos y)
  have hru : r u ≤ hmax proj r (proj u) := apply_le_hmax proj r rfl
  linarith

lemma isCompact_modelInvariantSet {X U : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] {γ : ℝ} (hγ₁ : γ < 1) (r : U → ℝ) :
    IsCompact (modelInvariantSet proj γ r) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsub : modelInvariantSet proj γ r ⊆
      Set.univ.pi fun x : X ↦
        Set.Icc (r (Classical.arbitrary (ActionFiber proj x)).1 / (1 - γ)) 0 := by
    intro δ hδ x _
    rw [mem_modelInvariantSet_iff] at hδ
    let u := Classical.arbitrary (ActionFiber proj x)
    have hru := hδ.2 u.1 x
    rw [u.2] at hru
    have hlow : r u.1 ≤ (1 - γ) * δ x := by linarith
    exact ⟨(div_le_iff₀' h1γ).mpr hlow, hδ.1 x⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_modelInvariantSet proj γ r) hsub

lemma norm_le_div_one_sub_hmax_of_mem_modelInvariantSet {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {γ : ℝ} (hγ₁ : γ < 1)
    {r : U → ℝ} {δ : X → ℝ} (hδ : δ ∈ modelInvariantSet proj γ r) :
    ‖δ‖ ≤ ‖hmax proj r‖ / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) h1γ.le)).mpr fun x ↦ ?_
  rw [mem_modelInvariantSet_iff] at hδ
  have hδx : δ x ≤ 0 := hδ.1 x
  have hmax_le : hmax proj r x ≤ (1 - γ) * δ x := by
    rw [hmax_apply]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    have hpu : proj u = x := mem_fiberFinset.mp hu
    have hru := hδ.2 u x
    rw [hpu] at hru
    linarith
  have hnorm_x : ‖δ x‖ = -δ x := by
    rw [Real.norm_eq_abs, abs_of_nonpos hδx]
  have hbound : (1 - γ) * ‖δ x‖ ≤ ‖hmax proj r‖ := by
    rw [hnorm_x]
    calc (1 - γ) * (-δ x) = -((1 - γ) * δ x) := by ring
      _ ≤ -hmax proj r x := neg_le_neg hmax_le
      _ ≤ |hmax proj r x| := neg_le_abs _
      _ ≤ ‖hmax proj r‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (hmax proj r) x
  exact (le_div_iff₀ h1γ).mpr (by simpa only [mul_comm] using hbound)

end ModelInvariantSet

section RobustNormalization

/-- Closed-loop reward trajectory `R̂_{t + 1} = ℓ_{h(R̂_t)}^{f_t}(R̂_t)` under a sequence of
transition models `fSeq : ℕ → U → PMF X` and a state-feedback law `h : (U → ℝ) → (X → ℝ)`. -/
def perturbedTraj {X U : Type*} [Fintype X] (proj : U → X) (fSeq : ℕ → U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) : ℕ → U → ℝ
  | 0 => r₀
  | t + 1 =>
      let r := perturbedTraj proj fSeq γ r₀ h t
      rewardTransform proj (fSeq t) γ (h r) r

@[simp]
lemma perturbedTraj_zero {X U : Type*} [Fintype X] (proj : U → X) (fSeq : ℕ → U → PMF X)
    (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) :
    perturbedTraj proj fSeq γ r₀ h 0 = r₀ := (rfl)

@[simp]
lemma perturbedTraj_succ {X U : Type*} [Fintype X] (proj : U → X) (fSeq : ℕ → U → PMF X)
    (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (t : ℕ) :
    perturbedTraj proj fSeq γ r₀ h (t + 1) =
      rewardTransform proj (fSeq t) γ (h (perturbedTraj proj fSeq γ r₀ h t))
        (perturbedTraj proj fSeq γ r₀ h t) := (rfl)

lemma perturbedTraj_succ_eq_add_inputMatrix {X U : Type*} [Fintype X] (proj : U → X)
    (fSeq : ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (t : ℕ) :
    perturbedTraj proj fSeq γ r₀ h (t + 1) =
      perturbedTraj proj fSeq γ r₀ h t +
        inputMatrix proj (fSeq t) γ *ᵥ h (perturbedTraj proj fSeq γ r₀ h t) := by
  rw [perturbedTraj_succ, rewardTransform_def, inputMatrix_mulVec]

/-- Robust normalization condition (`eq:suff_cond_normalization_stochastic`): for every
nonpositive reward `r`, `h r ∈ modelInvariantSet proj γ r` and
`h r x + γ * ‖h r‖ ≤ hmax proj r x + α * ‖hmax proj r‖` for all `x : X`. -/
def IsRobustNormalizing {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (h : (U → ℝ) → (X → ℝ)) : Prop :=
  ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
    h r ∈ modelInvariantSet proj γ r ∧
      ∀ x : X, h r x + γ * ‖h r‖ ≤ hmax proj r x + α * ‖hmax proj r‖

lemma isRobustNormalizing_def {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (h : (U → ℝ) → (X → ℝ)) :
    IsRobustNormalizing proj γ α h =
      (∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
        h r ∈ modelInvariantSet proj γ r ∧
          ∀ x : X, h r x + γ * ‖h r‖ ≤ hmax proj r x + α * ‖hmax proj r‖) := (rfl)

@[simp]
lemma isRobustNormalizing_iff {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (h : (U → ℝ) → (X → ℝ)) :
    IsRobustNormalizing proj γ α h ↔
      ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
        h r ∈ modelInvariantSet proj γ r ∧
          ∀ x : X, h r x + γ * ‖h r‖ ≤ hmax proj r x + α * ‖hmax proj r‖ := Iff.rfl

lemma perturbedTraj_nonpos {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X) {γ α : ℝ}
    {h : (U → ℝ) → (X → ℝ)} (hrob : IsRobustNormalizing proj γ α h) {r₀ : U → ℝ}
    (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) (u : U) :
    perturbedTraj proj fSeq γ r₀ h t u ≤ 0 := by
  induction t generalizing u with
  | zero => exact hr₀ u
  | succ t ih =>
      rw [perturbedTraj_succ]
      exact rewardTransform_nonpos_of_mem_modelInvariantSet (fSeq t) (hrob _ ih).1 u

lemma norm_hmax_rewardTransform_le_of_isRobustNormalizing {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) {h : (U → ℝ) → (X → ℝ)}
    (hrob : IsRobustNormalizing proj γ α h) {r : U → ℝ} (hr : ∀ u : U, r u ≤ 0) :
    ‖hmax proj (rewardTransform proj f γ (h r) r)‖ ≤ α * ‖hmax proj r‖ := by
  obtain ⟨hinv, hineq⟩ := hrob r hr
  let r' : U → ℝ := rewardTransform proj f γ (h r) r
  have hr' : ∀ u : U, r' u ≤ 0 := fun u ↦ rewardTransform_nonpos_of_mem_modelInvariantSet f hinv u
  have hmax' : ∀ x : X, hmax proj r' x ≤ 0 := (hmax_nonpos_iff proj r').mpr hr'
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα₀ (norm_nonneg _))).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (hmax' x)]
  obtain ⟨u, hu, hmaxu⟩ := Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x) r
  have hpu : proj u = x := mem_fiberFinset.mp hu
  have hru : r u = hmax proj r x := by
    rw [hmax_apply, hmaxu]
  have hr'u : r' u ≤ hmax proj r' x := apply_le_hmax proj r' hpu
  have hδ0 : ∀ y : X, h r y ≤ 0 := (mem_modelInvariantSet_iff proj γ r (h r)).mp hinv |>.1
  have hsum_bound : γ * ∑ y : X, (f u y).toReal * (-h r y) ≤ γ * ‖h r‖ := by
    have hsum1 : ∑ y : X, (f u y).toReal = 1 := by
      simpa only [transMatrix_apply] using transMatrix_row_sum f u
    have hpt : ∑ y : X, (f u y).toReal * (-h r y) ≤ ∑ y : X, (f u y).toReal * ‖h r‖ := by
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hny := norm_le_pi_norm (h r) y
      rw [Real.norm_eq_abs, abs_of_nonpos (hδ0 y)] at hny
      exact hny
    calc γ * ∑ y : X, (f u y).toReal * (-h r y)
        ≤ γ * ∑ y : X, (f u y).toReal * ‖h r‖ := mul_le_mul_of_nonneg_left hpt hγ₀
      _ = γ * ‖h r‖ := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hr'exp : -r' u = h r x - hmax proj r x + γ * ∑ y : X, (f u y).toReal * (-h r y) := by
    simp only [r', rewardTransform_apply, hpu, hru]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring
  have hstep : -hmax proj r' x ≤ -r' u := neg_le_neg hr'u
  have hx := hineq x
  linarith

lemma norm_hmax_perturbedTraj_le {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) {h : (U → ℝ) → (X → ℝ)} (hrob : IsRobustNormalizing proj γ α h)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) :
    ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ ≤ α ^ t * ‖hmax proj r₀‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [perturbedTraj_succ]
      have hnonpos : ∀ u : U, perturbedTraj proj fSeq γ r₀ h t u ≤ 0 :=
        perturbedTraj_nonpos proj fSeq hrob hr₀ t
      have hstep := norm_hmax_rewardTransform_le_of_isRobustNormalizing proj (fSeq t) hγ₀ hα₀
        hrob hnonpos
      calc ‖hmax proj (rewardTransform proj (fSeq t) γ
            (h (perturbedTraj proj fSeq γ r₀ h t)) (perturbedTraj proj fSeq γ r₀ h t))‖
          ≤ α * ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ := hstep
        _ ≤ α * (α ^ t * ‖hmax proj r₀‖) := mul_le_mul_of_nonneg_left ih hα₀
        _ = α ^ (t + 1) * ‖hmax proj r₀‖ := by rw [pow_succ']; ring

/-- Theorem `th:sufficient_condition_for_robust_normalization`: if a state-feedback law `h`
satisfies `IsRobustNormalizing proj γ α h` with `0 ≤ γ` and `0 ≤ α < 1`, then for any initial
nonpositive reward `r₀` and any model sequence `fSeq`, the trajectory `perturbedTraj` stays
nonpositive, decays geometrically in `‖hmax proj (R̂_t)‖`, and converges to the normal set
(`hmax proj (R̂_t) → 0`). -/
theorem sufficient_condition_for_robust_normalization {X U : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X)
    {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (h : (U → ℝ) → (X → ℝ))
    (hrob : IsRobustNormalizing proj γ α h) {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    (∀ (t : ℕ) (u : U), perturbedTraj proj fSeq γ r₀ h t u ≤ 0) ∧
      (∀ t : ℕ, ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ ≤ α ^ t * ‖hmax proj r₀‖) ∧
      Tendsto (fun t : ℕ ↦ hmax proj (perturbedTraj proj fSeq γ r₀ h t)) atTop (nhds 0) := by
  refine ⟨perturbedTraj_nonpos proj fSeq hrob hr₀,
    norm_hmax_perturbedTraj_le proj fSeq hγ₀ hα₀ hrob hr₀, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℕ ↦ α ^ t * ‖hmax proj r₀‖) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const ‖hmax proj r₀‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_hmax_perturbedTraj_le proj fSeq hγ₀ hα₀ hrob hr₀) hlim

/-- The full-output feedback `hmax proj` satisfies `IsRobustNormalizing proj γ α (hmax proj)` for
all `α ≥ γ` when `0 ≤ γ`. -/
theorem hmax_isRobustNormalizing {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγα : γ ≤ α) :
    IsRobustNormalizing proj γ α (hmax proj) := by
  intro r hr
  refine ⟨hmax_mem_modelInvariantSet proj hγ₀ hr, fun x ↦ ?_⟩
  have hmul : γ * ‖hmax proj r‖ ≤ α * ‖hmax proj r‖ :=
    mul_le_mul_of_nonneg_right hγα (norm_nonneg _)
  linarith

/-- Corollary `cor:full_feedback_is_robust`: for all `0 ≤ γ ≤ α < 1`, the full-output feedback
`hmax proj` satisfies `IsRobustNormalizing` and is geometrically normalizing for any model
sequence `fSeq` and nonpositive initial reward `r₀`. -/
theorem full_feedback_is_robust {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγα : γ ≤ α) (hα₁ : α < 1) {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    IsRobustNormalizing proj γ α (hmax proj) ∧
      (∀ (t : ℕ) (u : U), perturbedTraj proj fSeq γ r₀ (hmax proj) t u ≤ 0) ∧
      (∀ t : ℕ, ‖hmax proj (perturbedTraj proj fSeq γ r₀ (hmax proj) t)‖ ≤
        α ^ t * ‖hmax proj r₀‖) ∧
      Tendsto (fun t : ℕ ↦ hmax proj (perturbedTraj proj fSeq γ r₀ (hmax proj) t))
        atTop (nhds 0) :=
  ⟨hmax_isRobustNormalizing proj hγ₀ hγα,
    sufficient_condition_for_robust_normalization proj fSeq hγ₀ (hγ₀.trans hγα) hα₁
      (hmax proj) (hmax_isRobustNormalizing proj hγ₀ hγα) hr₀⟩

/-- Lemma `lem:geometric_input_convergence` (bound): any control law `h` satisfying
`IsRobustNormalizing proj γ α h` with `0 ≤ γ < 1` and `0 ≤ α` satisfies
`‖h (R̂_t)‖ ≤ (α ^ t / (1 - γ)) * ‖hmax proj r₀‖` for all `t : ℕ`. -/
theorem norm_perturbedTraj_input_le {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α) (h : (U → ℝ) → (X → ℝ))
    (hrob : IsRobustNormalizing proj γ α h) {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) :
    ‖h (perturbedTraj proj fSeq γ r₀ h t)‖ ≤ (α ^ t / (1 - γ)) * ‖hmax proj r₀‖ := by
  have hnonpos : ∀ u : U, perturbedTraj proj fSeq γ r₀ h t u ≤ 0 :=
    perturbedTraj_nonpos proj fSeq hrob hr₀ t
  have hmem : h (perturbedTraj proj fSeq γ r₀ h t) ∈
      modelInvariantSet proj γ (perturbedTraj proj fSeq γ r₀ h t) :=
    (hrob _ hnonpos).1
  have h1 : ‖h (perturbedTraj proj fSeq γ r₀ h t)‖ ≤
      ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ / (1 - γ) :=
    norm_le_div_one_sub_hmax_of_mem_modelInvariantSet proj hγ₁ hmem
  have h2 : ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ ≤ α ^ t * ‖hmax proj r₀‖ :=
    norm_hmax_perturbedTraj_le proj fSeq hγ₀ hα₀ hrob hr₀ t
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  calc ‖h (perturbedTraj proj fSeq γ r₀ h t)‖
      ≤ ‖hmax proj (perturbedTraj proj fSeq γ r₀ h t)‖ / (1 - γ) := h1
    _ ≤ (α ^ t * ‖hmax proj r₀‖) / (1 - γ) := div_le_div_of_nonneg_right h2 h1γ.le
    _ = (α ^ t / (1 - γ)) * ‖hmax proj r₀‖ := by ring

/-- Lemma `lem:geometric_input_convergence`: geometric decay and zero convergence of the feedback
inputs `h (R̂_t)` when `0 ≤ γ < 1` and `0 ≤ α < 1`. -/
theorem geometric_input_convergence {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (fSeq : ℕ → U → PMF X) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (h : (U → ℝ) → (X → ℝ))
    (hrob : IsRobustNormalizing proj γ α h) {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    (∀ t : ℕ, ‖h (perturbedTraj proj fSeq γ r₀ h t)‖ ≤ (α ^ t / (1 - γ)) * ‖hmax proj r₀‖) ∧
      Tendsto (fun t : ℕ ↦ h (perturbedTraj proj fSeq γ r₀ h t)) atTop (nhds 0) := by
  refine ⟨norm_perturbedTraj_input_le proj fSeq hγ₀ hγ₁ hα₀ h hrob hr₀, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℕ ↦ (α ^ t / (1 - γ)) * ‖hmax proj r₀‖) atTop (nhds 0) := by
    simpa only [zero_div, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).div_const (1 - γ)).mul_const
        ‖hmax proj r₀‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_perturbedTraj_input_le proj fSeq hγ₀ hγ₁ hα₀ h hrob hr₀) hlim

end RobustNormalization

end Papers.arxiv_2604_20433

end
