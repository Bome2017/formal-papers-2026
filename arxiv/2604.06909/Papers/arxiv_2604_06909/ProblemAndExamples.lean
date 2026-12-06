module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.Yosida

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
import PaperLib.Optimization.FirstOrder.PolyakStepsize

/-!
# Stochastic Nonexpansive Fixed Point Problem, Assumptions, and Examples

Formalizes Problem 1, Assumption 1, and Example 1(i)–(iii) from Section 2.1 of Hideaki Iiduka,
*Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems*
(`arXiv:2604.06909v1`), including the repaired variance upper bound and counterexample for the
zero-point problem in Example 1(ii).

## Main declarations

- **Problem 1 and Assumption 1**:
  `Papers.arxiv_2604_06909.IsProbWeights`, `Papers.arxiv_2604_06909.uniformProbWeights`,
  `Papers.arxiv_2604_06909.isProbWeights_uniformProbWeights`,
  `Papers.arxiv_2604_06909.expectedMap`, `Papers.arxiv_2604_06909.expectedMap_def`,
  `Papers.arxiv_2604_06909.expectedMap_apply`, `Papers.arxiv_2604_06909.varianceMap`,
  `Papers.arxiv_2604_06909.varianceMap_def`, `Papers.arxiv_2604_06909.varianceMap_apply`,
  `Papers.arxiv_2604_06909.IsNonexpansiveFamily`,
  `Papers.arxiv_2604_06909.HasBoundedVariance`,
  `Papers.arxiv_2604_06909.HasBoundedVarianceOn`,
  `Papers.arxiv_2604_06909.SatisfiesAssumption1`,
  `Papers.arxiv_2604_06909.lipschitzWith_one_expectedMap`,
  `Papers.arxiv_2604_06909.varianceMap_nonneg`,
  `Papers.arxiv_2604_06909.varianceMap_le_sum_norm_sq`,
  `Papers.arxiv_2604_06909.fixedPoints_expectedMap_eq_iInter`.
- **Example 1(i) — Convex feasibility problem**:
  `Papers.arxiv_2604_06909.projFamily`,
  `Papers.arxiv_2604_06909.fixedPoints_expectedMap_projFamily`,
  `Papers.arxiv_2604_06909.isNonexpansiveFamily_projFamily`,
  `Papers.arxiv_2604_06909.varianceMap_projFamily_le`.
- **Example 1(ii) — Zero point problem (with counterexample and repaired bound)**:
  `Papers.arxiv_2604_06909.cocoerciveStepFamily`,
  `Papers.arxiv_2604_06909.fixedPoints_expectedMap_cocoerciveStepFamily`,
  `Papers.arxiv_2604_06909.isNonexpansiveFamily_cocoerciveStepFamily`,
  `Papers.arxiv_2604_06909.varianceMap_cocoerciveStepFamily_le`,
  `Papers.arxiv_2604_06909.not_varianceMap_cocoerciveStepFamily_le_paper_bound`.
- **Example 1(iii) — Convex minimization problem**:
  `Papers.arxiv_2604_06909.gradStepFamily`,
  `Papers.arxiv_2604_06909.isCocoercive_of_convexOn_of_lipschitzWith_gradient`,
  `Papers.arxiv_2604_06909.fixedPoints_expectedMap_gradStepFamily`,
  `Papers.arxiv_2604_06909.isNonexpansiveFamily_gradStepFamily`,
  `Papers.arxiv_2604_06909.varianceMap_gradStepFamily_le`,
  `Papers.arxiv_2604_06909.varianceMap_grad_le_of_bounds`.

## Source correspondence

Read against `iiduka2026_v1.tex` (`arXiv:2604.06909v1`):

- Problem 2.1 (Section 2.1, lines 155–165):
  `IsProbWeights`, `expectedMap`, `varianceMap`.
- Assumption 2.1 (Section 2.1, lines 169–179) and nonexpansivity of `T` (line 444):
  `IsNonexpansiveFamily`, `HasBoundedVariance`, `HasBoundedVarianceOn`, `SatisfiesAssumption1`,
  `lipschitzWith_one_expectedMap`.
- Example 2.1(i) (Section 2.1, lines 186–198, 236–262):
  `projFamily`, `fixedPoints_expectedMap_projFamily`, `isNonexpansiveFamily_projFamily`,
  `varianceMap_projFamily_le`.
- Example 2.1(ii) (Section 2.1, lines 199–211, 264–303):
  `cocoerciveStepFamily`, `fixedPoints_expectedMap_cocoerciveStepFamily`,
  `isNonexpansiveFamily_cocoerciveStepFamily`, `varianceMap_cocoerciveStepFamily_le`,
  `not_varianceMap_cocoerciveStepFamily_le_paper_bound`.
- Example 2.1(iii) (Section 2.1, lines 212–232, 305–358):
  `gradStepFamily`, `isCocoercive_of_convexOn_of_lipschitzWith_gradient`,
  `fixedPoints_expectedMap_gradStepFamily`, `isNonexpansiveFamily_gradStepFamily`,
  `varianceMap_gradStepFamily_le`, `varianceMap_grad_le_of_bounds`.

## Formalization Notes

In `arXiv:2604.06909v1`, Section 2.1, Example 1(ii)(A2) (line 210) and its proof (lines 291–303):
the variance bound for `T_ξ(x) = x - β A_ξ(x)` on `B_r(x⋆)` omits the factor `β^2` when
converting `V[A_ξ(x)] ≤ r^2 / (β (2γ - β))` into `V[x - β A_ξ(x)] = β^2 V[A_ξ(x)]`, writing
`r^2 (β (2γ - β))^{-1}` instead of `β r^2 / (2γ - β)` (and dividing by `β (2γ - β)` at the
endpoint `β = 2γ`). `not_varianceMap_cocoerciveStepFamily_le_paper_bound` provides an explicit
counterexample at `n = 2, γ_1 = γ_2 = 2, β = 3, x⋆ = 0, x = 2, r = 2` where the true variance is
`9 / 4 > 4 / 3`, and `varianceMap_cocoerciveStepFamily_le` establishes the sharp bound
`β r^2 / (2γ - β)` for all `β ∈ (0, 2γ)`.
-/

public section

namespace Papers.arxiv_2604_06909

open Filter Set
open scoped BigOperators InnerProductSpace ENNReal NNReal Topology

/-! ### 1. Problem 1 and Assumption 1 -/

section ProblemAndAssumption

variable {ι H : Type*} [Fintype ι]

/-- Probability weight vector `p : ι → ℝ` on a finite index set (`0 ≤ p i` and `∑ i, p i = 1`). -/
@[expose] def IsProbWeights (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Discrete uniform probability weights `1 / n` on `Fin n` for `n > 0`. -/
@[expose] noncomputable def uniformProbWeights (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

/-- Discrete uniform weights on `Fin n` (`0 < n`) form a probability weight vector. -/
theorem isProbWeights_uniformProbWeights {n : ℕ} (hn : 0 < n) :
    IsProbWeights (uniformProbWeights n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun _ ↦ div_nonneg zero_le_one hn_pos.le, ?_⟩
  simp only [uniformProbWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]

/-- Every coordinate of `uniformProbWeights n` (`0 < n`) is strictly positive. -/
theorem uniformProbWeights_pos {n : ℕ} (hn : 0 < n) (i : Fin n) :
    0 < uniformProbWeights n i :=
  div_pos zero_lt_one (Nat.cast_pos.mpr hn)

/-- Expected mapping `T(x) = 𝔼_ξ[T_ξ(x)] = ∑ i, p i • T i x` (Problem 1). -/
@[expose] def expectedMap [AddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H) (x : H) : H :=
  ∑ i, p i • T i x

theorem expectedMap_def [AddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H) :
    expectedMap p T = fun x ↦ ∑ i, p i • T i x := rfl

theorem expectedMap_apply [AddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H) (x : H) :
    expectedMap p T x = ∑ i, p i • T i x := rfl

/-- Variance of the stochastic mapping `𝕍_ξ[T_ξ(x)] = ∑ i, p i * ‖T i x - T(x)‖^2`. -/
@[expose] def varianceMap [NormedAddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H)
    (x : H) : ℝ :=
  ∑ i, p i * ‖T i x - expectedMap p T x‖ ^ 2

theorem varianceMap_def [NormedAddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H) :
    varianceMap p T = fun x ↦ ∑ i, p i * ‖T i x - expectedMap p T x‖ ^ 2 := rfl

theorem varianceMap_apply [NormedAddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H) (x : H) :
    varianceMap p T x = ∑ i, p i * ‖T i x - expectedMap p T x‖ ^ 2 := rfl

/-- Assumption 1(A1): every constituent operator `T i` is nonexpansive (`1`-Lipschitz). -/
@[expose] def IsNonexpansiveFamily {ι H : Type*} [SeminormedAddCommGroup H]
    (T : ι → H → H) : Prop :=
  ∀ i, LipschitzWith 1 (T i)

/-- Assumption 1(A2) globally on `H`: `0 ≤ σ` and `𝕍_ξ[T_ξ(x)] ≤ σ^2` for all `x : H`. -/
@[expose] def HasBoundedVariance [NormedAddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H)
    (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x, varianceMap p T x ≤ σ ^ 2

/-- Assumption 1(A2) restricted to a subset `S ⊆ H`: `0 ≤ σ` and `𝕍_ξ[T_ξ(x)] ≤ σ^2` for all
`x ∈ S`. -/
@[expose] def HasBoundedVarianceOn [NormedAddCommGroup H] [Module ℝ H] (S : Set H) (p : ι → ℝ)
    (T : ι → H → H) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x ∈ S, varianceMap p T x ≤ σ ^ 2

/-- Combined Assumption 1 (`(A1)` and `(A2)`) with variance bound parameter `σ ≥ 0`. -/
@[expose] def SatisfiesAssumption1 [NormedAddCommGroup H] [Module ℝ H] (p : ι → ℝ) (T : ι → H → H)
    (σ : ℝ) : Prop :=
  IsNonexpansiveFamily T ∧ HasBoundedVariance p T σ

/-- Nonexpansivity of the expected mapping `T(x) = ∑ i, p i • T i x`. -/
theorem lipschitzWith_one_expectedMap [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T) :
    LipschitzWith 1 (expectedMap p T) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, expectedMap_apply, ← Finset.sum_sub_distrib,
    ← smul_sub]
  calc
    ‖∑ i, p i • (T i x - T i y)‖ ≤ ∑ i, ‖p i • (T i x - T i y)‖ := norm_sum_le _ _
    _ = ∑ i, p i * ‖T i x - T i y‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hp.1 i)]
    _ ≤ ∑ i, p i * ‖x - y‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlip := (lipschitzWith_iff_dist_le_mul.mp (hT i)) x y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
      exact mul_le_mul_of_nonneg_left hlip (hp.1 i)
    _ = (∑ i, p i) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖x - y‖ := by rw [hp.2, one_mul]

/-- Nonnegativity of `varianceMap p T x`. -/
theorem varianceMap_nonneg [NormedAddCommGroup H] [Module ℝ H] {p : ι → ℝ} (hp : IsProbWeights p)
    (T : ι → H → H) (x : H) : 0 ≤ varianceMap p T x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (sq_nonneg _)

/-- Exact variance-mean decomposition in a real inner product space:
`∑ i, p i * ‖u i - m‖^2 = ∑ i, p i * ‖u i‖^2 - ‖m‖^2` where `m = ∑ i, p i • u i`. -/
private lemma sum_weighted_norm_sub_sq_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ι → ℝ} (hp : IsProbWeights p) (u : ι → H) :
    ∑ i, p i * ‖u i - ∑ j, p j • u j‖ ^ 2 =
      (∑ i, p i * ‖u i‖ ^ 2) - ‖∑ j, p j • u j‖ ^ 2 := by
  have hterm : ∀ i, p i * ‖u i - ∑ j, p j • u j‖ ^ 2 =
      p i * ‖u i‖ ^ 2 - 2 * ⟪p i • u i, ∑ j, p j • u j⟫_ℝ +
        p i * ‖∑ j, p j • u j‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  calc
    ∑ i, p i * ‖u i - ∑ j, p j • u j‖ ^ 2
        = ∑ i, (p i * ‖u i‖ ^ 2 - 2 * ⟪p i • u i, ∑ j, p j • u j⟫_ℝ +
            p i * ‖∑ j, p j • u j‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i, p i * ‖u i‖ ^ 2) - 2 * ⟪∑ i, p i • u i, ∑ j, p j • u j⟫_ℝ +
          (∑ i, p i) * ‖∑ j, p j • u j‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, ← Finset.sum_mul]
    _ = (∑ i, p i * ‖u i‖ ^ 2) - ‖∑ j, p j • u j‖ ^ 2 := by
      rw [hp.2, one_mul, real_inner_self_eq_norm_sq]
      ring

/-- Upper bound `𝕍_ξ[T_ξ(x)] ≤ ∑ i, p i * ‖T i x‖^2`. -/
theorem varianceMap_le_sum_norm_sq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ι → ℝ} (hp : IsProbWeights p) (T : ι → H → H) (x : H) :
    varianceMap p T x ≤ ∑ i, p i * ‖T i x‖ ^ 2 := by
  rw [varianceMap_apply, expectedMap_apply, sum_weighted_norm_sub_sq_eq hp]
  linarith [sq_nonneg ‖∑ j, p j • T j x‖]

/-- **Common fixed-point characterization** (Bauschke–Combettes Proposition 4.47): if `p i > 0`
for all `i`, `∑ i, p i = 1`, each `T i` is nonexpansive on a real inner product space `H`, and
`⋂ i, Fix(T i)` is nonempty, then `Fix(∑ i, p i • T i) = ⋂ i, Fix(T i)`. -/
theorem fixedPoints_expectedMap_eq_iInter [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    (hne : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (expectedMap p T) = ⋂ i, Function.fixedPoints (T i) := by
  have hp : IsProbWeights p := ⟨fun i ↦ (hp_pos i).le, hp_sum⟩
  ext x
  simp only [Function.mem_fixedPoints_iff, Set.mem_iInter]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hne
    simp only [Set.mem_iInter, Function.mem_fixedPoints_iff] at hz
    let u : ι → H := fun i ↦ T i x - z
    have hu_sum : ∑ i, p i • u i = x - z := by
      calc
        ∑ i, p i • u i = (∑ i, p i • T i x) - (∑ i, p i) • z := by
          simp only [u, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = x - z := by rw [← expectedMap_apply, hx, hp_sum, one_smul]
    have hvar_eq := sum_weighted_norm_sub_sq_eq hp u
    rw [hu_sum] at hvar_eq
    have hvar_nonpos : ∑ i, p i * ‖u i - (x - z)‖ ^ 2 ≤ 0 := by
      rw [hvar_eq]
      have hle : ∑ i, p i * ‖u i‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
        calc
          ∑ i, p i * ‖u i‖ ^ 2 ≤ ∑ i, p i * ‖x - z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlip := (lipschitzWith_iff_dist_le_mul.mp (hT i)) x z
            simp only [NNReal.coe_one, one_mul, dist_eq_norm, hz i] at hlip
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hlip 2) (hp.1 i)
          _ = (∑ i, p i) * ‖x - z‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = ‖x - z‖ ^ 2 := by rw [hp_sum, one_mul]
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hp.1 i) (sq_nonneg _)).mp
      (le_antisymm hvar_nonpos (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (sq_nonneg _)))
    intro i
    have hi := hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hp0 | hnorm0
    · exact absurd hp0 (hp_pos i).ne'
    · have hsub : u i - (x - z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hdiff : T i x - x = 0 := by
        have hrel : T i x - x = u i - (x - z) := by simp only [u]; abel
        rw [hrel, hsub]
      exact sub_eq_zero.mp hdiff
  · calc
      expectedMap p T x = ∑ i, p i • x := by simp only [expectedMap_apply, hx]
      _ = (∑ i, p i) • x := (Finset.sum_smul).symm
      _ = x := by rw [hp_sum, one_smul]

end ProblemAndAssumption

/-! ### 2. Example 1(i): Convex Feasibility Problem -/

section ConvexFeasibilityExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Family of Hilbert metric projections `P_i = P_{C_i}` onto nonempty complete convex sets `C_i`
(Example 1(i)). -/
@[expose] noncomputable def projFamily {n : ℕ} (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (i : Fin n) (x : H) : H :=
  GameTheory.hilbertProjection (C i) (hne i) (hcomp i) (hconv i) x

/-- Every projection `P_i` in `projFamily` is nonexpansive (`Example 1(i)(A1)`). -/
theorem isNonexpansiveFamily_projFamily {n : ℕ} (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) :
    IsNonexpansiveFamily (projFamily C hne hcomp hconv) := fun i ↦
  GameTheory.lipschitzWith_one_hilbertProjection (C i) (hne i) (hcomp i) (hconv i)

/-- Under `C = ⋂_{i=1}^n C_i ≠ ∅`, `Fix(1/n ∑_{i=1}^n P_i) = C` (Example 1(i)). -/
theorem fixedPoints_expectedMap_projFamily {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (hinter : (⋂ i, C i).Nonempty) :
    Function.fixedPoints
        (expectedMap (uniformProbWeights n) (projFamily C hne hcomp hconv)) =
      ⋂ i, C i := by
  have hfix_i : ∀ i, Function.fixedPoints (projFamily C hne hcomp hconv i) = C i := by
    intro i
    ext x
    simp only [Function.mem_fixedPoints_iff, projFamily]
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ GameTheory.hilbertProjection_eq_self (hne i) (hcomp i) (hconv i) hx⟩
    rw [← hx]
    exact GameTheory.hilbertProjection_mem (C i) (hne i) (hcomp i) (hconv i) x
  have hinter' : (⋂ i, Function.fixedPoints (projFamily C hne hcomp hconv i)).Nonempty := by
    simpa only [hfix_i] using hinter
  rw [fixedPoints_expectedMap_eq_iInter (uniformProbWeights_pos hn)
    (isProbWeights_uniformProbWeights hn).2
    (isNonexpansiveFamily_projFamily C hne hcomp hconv) hinter']
  simp only [hfix_i]

/-- Variance bound `𝕍_{ξ ~ DU(n)}[P_ξ(x)] ≤ (r + ‖x⋆‖)^2` for `x⋆ ∈ ⋂ C_i` and `x ∈ B_r(x⋆)`
(Example 1(i)(A2)). -/
theorem varianceMap_projFamily_le {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) {xStar x : H} {r : ℝ}
    (hxStar : xStar ∈ ⋂ i, C i) (hx : x ∈ Metric.closedBall xStar r) :
    varianceMap (uniformProbWeights n) (projFamily C hne hcomp hconv) x ≤
      (r + ‖xStar‖) ^ 2 := by
  have hp := isProbWeights_uniformProbWeights hn
  have hdist : ‖x - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hnorm_le : ∀ i, ‖projFamily C hne hcomp hconv i x‖ ≤ r + ‖xStar‖ := by
    intro i
    have hxi : xStar ∈ C i := Set.mem_iInter.mp hxStar i
    have hpi_xStar : projFamily C hne hcomp hconv i xStar = xStar :=
      GameTheory.hilbertProjection_eq_self (hne i) (hcomp i) (hconv i) hxi
    have hlip := (lipschitzWith_iff_dist_le_mul.mp
      (isNonexpansiveFamily_projFamily C hne hcomp hconv i)) x xStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hpi_xStar] at hlip
    have hins := norm_le_insert' (projFamily C hne hcomp hconv i x) xStar
    linarith
  calc
    varianceMap (uniformProbWeights n) (projFamily C hne hcomp hconv) x
        ≤ ∑ i, uniformProbWeights n i * ‖projFamily C hne hcomp hconv i x‖ ^ 2 :=
      varianceMap_le_sum_norm_sq hp _ x
    _ ≤ ∑ i, uniformProbWeights n i * (r + ‖xStar‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le i) 2) (hp.1 i)
    _ = (∑ i, uniformProbWeights n i) * (r + ‖xStar‖) ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (r + ‖xStar‖) ^ 2 := by rw [hp.2, one_mul]

end ConvexFeasibilityExample

/-! ### 3. Example 1(ii): Zero Point Problem -/

section ZeroPointExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Family of forward-step operators `T_i(x) = x - β • A_i(x)` (Example 1(ii)). -/
@[expose] def cocoerciveStepFamily {n : ℕ} (β : ℝ) (A : Fin n → H → H) (i : Fin n) (x : H) : H :=
  x - β • A i x

/-- Nonexpansivity of `T_i = Id - β A_i` when `A_i` is `γ_i`-cocoercive and `β ∈ (0, 2γ_min]`
(Example 1(ii)(A1)). -/
theorem isNonexpansiveFamily_cocoerciveStepFamily {n : ℕ} {γ : Fin n → ℝ} {γ_min β : ℝ}
    {A : Fin n → H → H} (hγ_min : ∀ i, γ_min ≤ γ i)
    (hA : ∀ i, IsCocoercive (γ i) (A i)) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2 * γ_min) :
    IsNonexpansiveFamily (cocoerciveStepFamily β A) := by
  intro i
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, cocoerciveStepFamily]
  have hsq : ‖(x - β • A i x) - (y - β • A i y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsplit : (x - β • A i x) - (y - β • A i y) = (x - y) - β • (A i x - A i y) := by
      rw [smul_sub]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ0]
    have hco : γ i * ‖A i x - A i y‖ ^ 2 ≤ ⟪x - y, A i x - A i y⟫_ℝ := by
      rw [real_inner_comm]
      exact hA i x y
    have hγi : β ≤ 2 * γ i := by linarith [hγ_min i]
    have hquad : (β * ‖A i x - A i y‖) ^ 2 ≤ 2 * (β * ⟪x - y, A i x - A i y⟫_ℝ) := by
      calc
        (β * ‖A i x - A i y‖) ^ 2 = β * (β * ‖A i x - A i y‖ ^ 2) := by ring
        _ ≤ β * (2 * γ i * ‖A i x - A i y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hγi (sq_nonneg ‖A i x - A i y‖)) hβ0
        _ = 2 * (β * (γ i * ‖A i x - A i y‖ ^ 2)) := by ring
        _ ≤ 2 * (β * ⟪x - y, A i x - A i y⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hco hβ0) zero_le_two
    linarith
  nlinarith [norm_nonneg ((x - β • A i x) - (y - β • A i y)), norm_nonneg (x - y)]

/-- Fixed-point characterization `Fix(1/n ∑_{i=1}^n (Id - β A_i)) = ⋂_{i=1}^n A_i^{-1}(0)`
(Example 1(ii)). -/
theorem fixedPoints_expectedMap_cocoerciveStepFamily {n : ℕ} (hn : 0 < n)
    {γ : Fin n → ℝ} {γ_min β : ℝ} {A : Fin n → H → H}
    (hγ_min : ∀ i, γ_min ≤ γ i) (hA : ∀ i, IsCocoercive (γ i) (A i))
    (hβ0 : 0 < β) (hβ2 : β ≤ 2 * γ_min)
    (hinter : (⋂ i, {x : H | A i x = 0}).Nonempty) :
    Function.fixedPoints
        (expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)) =
      ⋂ i, {x : H | A i x = 0} := by
  have hfix_i : ∀ i, Function.fixedPoints (cocoerciveStepFamily β A i) = {x : H | A i x = 0} := by
    intro i
    ext x
    simp only [Function.mem_fixedPoints_iff, cocoerciveStepFamily, Set.mem_ofPred_eq,
      sub_eq_self, smul_eq_zero, hβ0.ne', false_or]
  have hinter' : (⋂ i, Function.fixedPoints (cocoerciveStepFamily β A i)).Nonempty := by
    simpa only [hfix_i] using hinter
  rw [fixedPoints_expectedMap_eq_iInter (uniformProbWeights_pos hn)
    (isProbWeights_uniformProbWeights hn).2
    (isNonexpansiveFamily_cocoerciveStepFamily hγ_min hA hβ0.le hβ2) hinter']
  simp only [hfix_i]

/-- Repaired variance bound for Example 1(ii)(A2): for `β ∈ (0, 2γ_min)`, `x⋆ ∈ ⋂ A_i^{-1}(0)`,
and `x ∈ B_r(x⋆)`,
`𝕍_{ξ ~ DU(n)}[x - β A_ξ(x)] ≤ β r^2 / (2γ_min - β)`. -/
theorem varianceMap_cocoerciveStepFamily_le {n : ℕ} (hn : 0 < n)
    {γ : Fin n → ℝ} {γ_min β : ℝ} {A : Fin n → H → H}
    (hγ_min : ∀ i, γ_min ≤ γ i) (hA : ∀ i, IsCocoercive (γ i) (A i))
    (hβ0 : 0 < β) (hβ2 : β < 2 * γ_min) {xStar x : H} {r : ℝ}
    (hxStar : xStar ∈ ⋂ i, {z : H | A i z = 0}) (hx : x ∈ Metric.closedBall xStar r) :
    varianceMap (uniformProbWeights n) (cocoerciveStepFamily β A) x ≤
      β * r ^ 2 / (2 * γ_min - β) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hdist : ‖x - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hden_pos : 0 < β * (2 * γ_min - β) := mul_pos hβ0 (sub_pos.mpr hβ2)
  have hAi_bound : ∀ i, ‖A i x‖ ^ 2 ≤ r ^ 2 / (β * (2 * γ_min - β)) := by
    intro i
    have hAi0 : A i xStar = 0 := Set.mem_iInter.mp hxStar i
    have hco : γ i * ‖A i x‖ ^ 2 ≤ ⟪x - xStar, A i x⟫_ℝ := by
      rw [real_inner_comm]
      simpa only [hAi0, sub_zero] using hA i x xStar
    have hstep_sq : 0 ≤ ‖(x - xStar) - β • A i x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ0.le] at hstep_sq
    have hγi : 2 * γ_min ≤ 2 * γ i := by linarith [hγ_min i]
    have hdist_sq : ‖x - xStar‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hmul : β * (2 * γ_min - β) * ‖A i x‖ ^ 2 ≤ r ^ 2 := by
      calc
        β * (2 * γ_min - β) * ‖A i x‖ ^ 2
            = β * (2 * γ_min * ‖A i x‖ ^ 2) - β ^ 2 * ‖A i x‖ ^ 2 := by ring
        _ ≤ β * (2 * γ i * ‖A i x‖ ^ 2) - β ^ 2 * ‖A i x‖ ^ 2 := by
            nlinarith [sq_nonneg ‖A i x‖]
        _ ≤ 2 * (β * ⟪x - xStar, A i x⟫_ℝ) - (β * ‖A i x‖) ^ 2 := by
            nlinarith
        _ ≤ ‖x - xStar‖ ^ 2 := by linarith
        _ ≤ r ^ 2 := hdist_sq
    exact (le_div_iff₀' hden_pos).mpr hmul
  have hvar_eq : varianceMap (uniformProbWeights n) (cocoerciveStepFamily β A) x =
      β ^ 2 * varianceMap (uniformProbWeights n) A x := by
    simp only [varianceMap_apply, expectedMap_apply, cocoerciveStepFamily]
    have hmean : ∑ j : Fin n, uniformProbWeights n j • (x - β • A j x) =
        x - β • ∑ j : Fin n, uniformProbWeights n j • A j x := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, mul_comm]
      rw [← Finset.sum_smul, hp.2, one_smul]
    rw [hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : (x - β • A i x) - (x - β • ∑ j, uniformProbWeights n j • A j x) =
        -(β • (A i x - ∑ j, uniformProbWeights n j • A j x)) := by
      rw [smul_sub]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hβ0.le]
    ring
  rw [hvar_eq]
  have hvarA : varianceMap (uniformProbWeights n) A x ≤ r ^ 2 / (β * (2 * γ_min - β)) := by
    calc
      varianceMap (uniformProbWeights n) A x
          ≤ ∑ i, uniformProbWeights n i * ‖A i x‖ ^ 2 := varianceMap_le_sum_norm_sq hp A x
      _ ≤ ∑ i, uniformProbWeights n i * (r ^ 2 / (β * (2 * γ_min - β))) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAi_bound i) (hp.1 i)
      _ = (∑ i, uniformProbWeights n i) * (r ^ 2 / (β * (2 * γ_min - β))) :=
        (Finset.sum_mul _ _ _).symm
      _ = r ^ 2 / (β * (2 * γ_min - β)) := by rw [hp.2, one_mul]
  calc
    β ^ 2 * varianceMap (uniformProbWeights n) A x
        ≤ β ^ 2 * (r ^ 2 / (β * (2 * γ_min - β))) :=
      mul_le_mul_of_nonneg_left hvarA (sq_nonneg β)
    _ = β * r ^ 2 / (2 * γ_min - β) := by
      have hβ_ne : β ≠ 0 := hβ0.ne'
      have hsub_ne : 2 * γ_min - β ≠ 0 := (sub_pos.mpr hβ2).ne'
      field_simp [hβ_ne, hsub_ne]

/-- **Counterexample to the displayed variance bound in Example 1(ii)(A2)** (`arXiv:2604.06909v1`,
line 210): on `ℝ` with `n = 2`, `A_0(x) = (1/2) x`, `A_1(x) = 0` (`γ_0 = γ_1 = γ = 2`),
`β = 3 ∈ (0, 2γ)`, `x⋆ = 0`, `x = 2`, and `r = 2`, the true variance is `9 / 4`, which strictly
exceeds the displayed expression `r^2 (β (2γ - β))^{-1} = 4 / 3`. -/
theorem not_varianceMap_cocoerciveStepFamily_le_paper_bound :
    let A : Fin 2 → ℝ → ℝ := ![fun x ↦ (1 / 2 : ℝ) * x, fun _ ↦ 0]
    (∀ i, IsCocoercive (2 : ℝ) (A i)) ∧
      ((0 : ℝ) ∈ ⋂ i, {z : ℝ | A i z = 0}) ∧
      ((2 : ℝ) ∈ Metric.closedBall (0 : ℝ) 2) ∧
      ((2 : ℝ) ^ 2 * (3 * (2 * 2 - 3))⁻¹ <
        varianceMap (uniformProbWeights 2) (cocoerciveStepFamily 3 A) 2) := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · intro x y; simp [A, inner]; nlinarith [sq_nonneg (x - y)]
    · intro x y; simp [A, inner]
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i
    fin_cases i <;> simp [A]
  · simp [Metric.mem_closedBall, dist_eq_norm]
  · simp only [varianceMap_apply, expectedMap_apply, uniformProbWeights, cocoerciveStepFamily,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, A, smul_eq_mul,
      Real.norm_eq_abs]
    norm_num

end ZeroPointExample

/-! ### 4. Example 1(iii): Convex Minimization Problem -/

section ConvexMinimizationExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Family of stochastic gradient descent steps `T_i(x) = x - η • g_i(x)`
(Example 1(iii)). -/
@[expose] def gradStepFamily {n : ℕ} (η : ℝ) (g : Fin n → H → H) (i : Fin n) (x : H) : H :=
  x - η • g i x

/-- **Baillon–Haddad theorem**: a convex differentiable function `f : H → ℝ` whose gradient `grad`
is `(1 / L)`-Lipschitz (`0 < L`) has `L`-cocoercive gradient (`Baillon 1977, Théorème 5`). -/
theorem isCocoercive_of_convexOn_of_lipschitzWith_gradient {L : ℝ} (hL : 0 < L)
    {f : H → ℝ} {grad : H → H} (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (grad x) x)
    (hlip : LipschitzWith (Real.toNNReal (1 / L)) grad) :
    IsCocoercive L grad := by
  intro x y
  have hbh :=
    PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt hconv hgrad hlip y x
  have h1L : ((Real.toNNReal (1 / L) : ℝ≥0) : ℝ) = 1 / L :=
    Real.coe_toNNReal (1 / L) (by positivity)
  rw [h1L] at hbh
  have hmul : L * ‖grad x - grad y‖ ^ 2 ≤ L * ((1 / L) * ⟪grad x - grad y, x - y⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hbh hL.le
  have hL_ne : L ≠ 0 := hL.ne'
  calc
    L * ‖grad x - grad y‖ ^ 2 ≤ L * ((1 / L) * ⟪grad x - grad y, x - y⟫_ℝ) := hmul
    _ = ⟪grad x - grad y, x - y⟫_ℝ := by field_simp [hL_ne]

/-- Nonexpansivity of `T_i = Id - η ∇f_i` when each `f_i` is convex and `(1 / L_i)`-smooth and
`η ∈ (0, 2 L_min]` (Example 1(iii)(A1)). -/
theorem isNonexpansiveFamily_gradStepFamily {n : ℕ} {L : Fin n → ℝ} {L_min η : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hL_pos : ∀ i, 0 < L i) (hL_min : ∀ i, L_min ≤ L i)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (1 / L i)) (grad i))
    (hη0 : 0 ≤ η) (hη2 : η ≤ 2 * L_min) :
    IsNonexpansiveFamily (gradStepFamily η grad) :=
  isNonexpansiveFamily_cocoerciveStepFamily hL_min
    (fun i ↦ isCocoercive_of_convexOn_of_lipschitzWith_gradient
      (hL_pos i) (hconv i) (hgrad i) (hlip i))
    hη0 hη2

/-- Fixed-point characterization `Fix(Id - η ∇f) = argmin f` for convex differentiable
`f(x) = (1 / n) ∑_{i=1}^n f_i(x)` and `η > 0` (Example 1(iii)). -/
theorem fixedPoints_expectedMap_gradStepFamily {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x) :
    Function.fixedPoints
        (expectedMap (uniformProbWeights n) (gradStepFamily η grad)) =
      {x : H | IsMinOn (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) Set.univ x} := by
  have hp := isProbWeights_uniformProbWeights hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean_grad : ∀ x,
      expectedMap (uniformProbWeights n) (gradStepFamily η grad) x =
        x - η • ((1 / (n : ℝ)) • ∑ i, grad i x) := fun x ↦ by
    simp only [expectedMap_apply, gradStepFamily, uniformProbWeights, smul_sub,
      Finset.sum_sub_distrib, Finset.smul_sum]
    rw [← Finset.sum_smul]
    have hsum1 : (∑ _ : Fin n, (1 / (n : ℝ))) = 1 := hp.2
    rw [hsum1, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  have hf_conv : ConvexOn ℝ Set.univ (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) := by
    have hsum : ConvexOn ℝ Set.univ (fun y ↦ ∑ i : Fin n, f i y) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [smul_eq_mul] using (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    exact hsum.smul (by positivity)
  have hf_grad : ∀ x, HasGradientAt (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y)
      ((1 / (n : ℝ)) • ∑ i, grad i x) x := by
    intro x
    have hfd_sum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
        (∑ i : Fin n, InnerProductSpace.toDual ℝ H (grad i x)) x := by
      convert HasFDerivAt.sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp (hgrad i x)
      simp
    have hgrad_sum : HasGradientAt (fun y ↦ ∑ i : Fin n, f i y) (∑ i, grad i x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      exact hfd_sum
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    convert (hasGradientAt_iff_hasFDerivAt.mp hgrad_sum).const_smul (1 / (n : ℝ))
  ext x
  simp only [Function.mem_fixedPoints_iff, hmean_grad, sub_eq_self, Set.mem_ofPred_eq]
  refine ⟨fun h0 y _ ↦ ?_, fun hmin ↦ ?_⟩
  · have hgv0 : (1 / (n : ℝ)) • ∑ i, grad i x = 0 :=
      (smul_eq_zero.mp h0).resolve_left hη.ne'
    have hline : HasDerivAt (fun t : ℝ ↦ (1 / (n : ℝ)) * ∑ i, f i (x + t • (y - x))) 0 0 := by
      have hc := (hasGradientAt_iff_hasFDerivAt.mp (hf_grad x)).comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x) (by simp)
      rw [hgv0, map_zero, zero_apply] at hc
      exact hc
    have hslope : Tendsto
        (fun t : ℝ ↦ ((1 / (n : ℝ)) * ∑ i, f i (x + t • (y - x)) -
          (1 / (n : ℝ)) * ∑ i, f i x) / t) (𝓝[>] 0) (𝓝 0) := by
      simpa [div_eq_inv_mul] using hline.tendsto_slope_zero_right
    have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ((1 / (n : ℝ)) * ∑ i, f i (x + t • (y - x)) -
          (1 / (n : ℝ)) * ∑ i, f i x) / t ≤
          (1 / (n : ℝ)) * ∑ i, f i y - (1 / (n : ℝ)) * ∑ i, f i x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_t := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hpt, smul_eq_mul, smul_eq_mul] at hconv_t
      rw [div_le_iff₀ ht.1]
      linarith
    have hnonneg : 0 ≤ (1 / (n : ℝ)) * ∑ i, f i y - (1 / (n : ℝ)) * ∑ i, f i x :=
      le_of_tendsto hslope hle_slope
    exact sub_nonneg.mp hnonneg
  · set v := (1 / (n : ℝ)) • ∑ i, grad i x
    have hline : HasDerivAt (fun t : ℝ ↦ (1 / (n : ℝ)) * ∑ i, f i (x + t • v))
        ⟪v, v⟫_ℝ 0 := by
      convert (hasGradientAt_iff_hasFDerivAt.mp (hf_grad x)).comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp) using 2
      · rfl
      · simp only [v, one_div, InnerProductSpace.toDual_apply_apply, one_smul, real_inner_smul_left,
          real_inner_smul_right, sum_inner, inner_sum]
    have hlmin : IsLocalMin (fun t : ℝ ↦ (1 / (n : ℝ)) * ∑ i, f i (x + t • v)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (x + t • v))
    have hv0 : v = 0 := inner_self_eq_zero.mp (hlmin.hasDerivAt_eq_zero hline)
    rw [hv0, smul_zero]

omit [CompleteSpace H] in
/-- Variance bound `𝕍_{ξ ~ DU(n)}[x - η g_ξ(x)] ≤ (η σ_g)^2` under unbiasedness `(C1)` and
gradient variance bound `(C2)` (Example 1(iii)(A2)). -/
theorem varianceMap_gradStepFamily_le {n : ℕ} (hn : 0 < n) {η σ_g : ℝ}
    {g : Fin n → H → H} {grad_f : H → H}
    (hC1 : ∀ x, expectedMap (uniformProbWeights n) g x = grad_f x)
    (hC2 : ∀ x, ∑ i, uniformProbWeights n i * ‖g i x - grad_f x‖ ^ 2 ≤ σ_g ^ 2) (x : H) :
    varianceMap (uniformProbWeights n) (gradStepFamily η g) x ≤ (η * σ_g) ^ 2 := by
  have hp := isProbWeights_uniformProbWeights hn
  have hvar_eq : varianceMap (uniformProbWeights n) (gradStepFamily η g) x =
      η ^ 2 * varianceMap (uniformProbWeights n) g x := by
    simp only [varianceMap_apply, expectedMap_apply, gradStepFamily]
    have hmean : ∑ j : Fin n, uniformProbWeights n j • (x - η • g j x) =
        x - η • ∑ j : Fin n, uniformProbWeights n j • g j x := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, mul_comm]
      rw [← Finset.sum_smul, hp.2, one_smul]
    rw [hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : (x - η • g i x) - (x - η • ∑ j, uniformProbWeights n j • g j x) =
        -(η • (g i x - ∑ j, uniformProbWeights n j • g j x)) := by
      rw [smul_sub]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hvar_eq, varianceMap_apply, hC1 x]
  calc
    η ^ 2 * ∑ i, uniformProbWeights n i * ‖g i x - grad_f x‖ ^ 2 ≤ η ^ 2 * σ_g ^ 2 :=
      mul_le_mul_of_nonneg_left (hC2 x) (sq_nonneg η)
    _ = (η * σ_g) ^ 2 := by ring

/-- Particular variance bound for full-component stochastic gradients `g_i = ∇f_i` when
`f_i⋆ ≤ f_i(y)` for all `y` and `f_i(x) ≤ f_i⋆⋆` (Example 1(iii), line 231):
`𝕍_{ξ ~ DU(n)}[∇f_ξ(x)] ≤ (2 / n) ∑_{i=1}^n (f_i⋆⋆ - f_i⋆) / L_i`. -/
theorem varianceMap_grad_le_of_bounds {n : ℕ} (hn : 0 < n) {L f_star f_star_star : Fin n → ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hL_pos : ∀ i, 0 < L i)
    (hgrad : ∀ i y, HasGradientAt (f i) (grad i y) y)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (1 / L i)) (grad i))
    (hlow : ∀ i y, f_star i ≤ f i y)
    {x : H} (hupp : ∀ i, f i x ≤ f_star_star i) :
    varianceMap (uniformProbWeights n) grad x ≤
      (2 / (n : ℝ)) * ∑ i, (f_star_star i - f_star i) / L i := by
  have hp := isProbWeights_uniformProbWeights hn
  have hgrad_norm : ∀ i, ‖grad i x‖ ^ 2 ≤ 2 * (f_star_star i - f_star i) / L i := by
    intro i
    have hLi_pos : 0 < L i := hL_pos i
    have h1L_pos : (0 : ℝ≥0) < Real.toNNReal (1 / L i) :=
      Real.toNNReal_pos.mpr (by positivity)
    have hbound := (TauCeti.norm_sq_le_two_mul_sub_of_hasGradientAt
      h1L_pos (hgrad i) (hlip i) (hlow i) x).1
    have h1L_coe : ((Real.toNNReal (1 / L i) : ℝ≥0) : ℝ) = 1 / L i :=
      Real.coe_toNNReal (1 / L i) (by positivity)
    rw [h1L_coe] at hbound
    calc
      ‖grad i x‖ ^ 2 ≤ 2 * (1 / L i) * (f i x - f_star i) := hbound
      _ ≤ 2 * (1 / L i) * (f_star_star i - f_star i) := by
        have hsub : f i x - f_star i ≤ f_star_star i - f_star i := by linarith [hupp i]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 * (f_star_star i - f_star i) / L i := by ring
  calc
    varianceMap (uniformProbWeights n) grad x
        ≤ ∑ i, uniformProbWeights n i * ‖grad i x‖ ^ 2 := varianceMap_le_sum_norm_sq hp grad x
    _ ≤ ∑ i, uniformProbWeights n i * (2 * (f_star_star i - f_star i) / L i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgrad_norm i) (hp.1 i)
    _ = (2 / (n : ℝ)) * ∑ i, (f_star_star i - f_star i) / L i := by
      simp only [uniformProbWeights, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

end ConvexMinimizationExample

end Papers.arxiv_2604_06909
