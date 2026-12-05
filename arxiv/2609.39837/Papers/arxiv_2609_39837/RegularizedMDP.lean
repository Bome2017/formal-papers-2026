module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SimplexMirror
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Regularized MDPs, Bellman Operators, Performance Difference, and Three-Point Descent

Formalization of Section 2 of Qipei Chen, Wenye Li, Yule Sun, and
Ke Wei, *Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- `IsNormalizedReward`, `IsPolicyInteriorDom`, `regPolicyVal`, `regReward`,
  `stateTransitionMatrix`, `stateActionTransitionMatrix`.
- `regBellmanOp`, `regPolicyValue`, `regPolicyDistValue`, `regQBellmanOp`, `regPolicyQValue`.
- `regOptBellmanOp`, `regOptQBellmanOp`, `regOptValue`, `regOptQValue`, `regOptPolicy`.
- `discountedVisitation`, `performance_difference_eq_bellman`, `performance_difference_eq_q`,
  `abs_regPolicyValue_le`, `abs_regPolicyQValue_le`, `abs_regOptValue_le`,
  `abs_regOptQValue_le`.
- `bregmanStateDiv`, `bregmanDistDiv`, `IsPMDStep`, `pmdNextPolicy`,
  `IsPMDStep.isPolicyInteriorDom`, `IsPMDStep.three_point_le`, `IsPMDStep.three_point_policy_le`,
  `bregmanStateDiv_ge_of_isSimplexStrongConvex`, `bregmanDistDiv_ge_of_isSimplexStrongConvex`,
  `IsPMDStep.eq_of_isSimplexStrongConvex`.

## Source correspondence

Corresponds to `problem_setting.tex`:
- , :
  `IsNormalizedReward`, `IsPolicyInteriorDom`.
- : `regBellmanOp`, `regPolicyValue`, `regQBellmanOp`,
  `regPolicyQValue`, monotonicity, $\gamma$-contraction, uniqueness, $V$–$Q$ duality,
  Neumann series.
- Optimal regularized Bellman operators and policy: `regOptBellmanOp`, `regOptQBellmanOp`,
  `regOptValue`, `regOptQValue`, `regOptPolicy`, and $\tau = 0$ bridge lemmas.
- : `performance_difference_eq_bellman`, `performance_difference_eq_q`.
- : `abs_regPolicyValue_le`, `abs_regPolicyQValue_le`.
-  & : `IsPMDStep`,
  `pmdNextPolicy`, `IsPMDStep.isPolicyInteriorDom`, `IsPMDStep.three_point_le`,
  `IsPMDStep.three_point_policy_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Standing Assumptions and Transition Matrices -/

section StandingNotation
variable {S A : Type*}

/-- Normalized immediate reward assumption $0 \le r(s, a) \le 1$. -/
def IsNormalizedReward (r : S → A → ℝ) : Prop := ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1

lemma isNormalizedReward_def (r : S → A → ℝ) :
    IsNormalizedReward r = ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1 := by unfold IsNormalizedReward; rfl

@[simp, grind =] lemma isNormalizedReward_iff {r : S → A → ℝ} :
    IsNormalizedReward r ↔ ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1 := by unfold IsNormalizedReward; rfl

lemma IsNormalizedReward.nonneg {r : S → A → ℝ} (hr : IsNormalizedReward r) (s : S) (a : A) :
    0 ≤ r s a := ((isNormalizedReward_iff.mp hr) s a).1

lemma IsNormalizedReward.le_one {r : S → A → ℝ} (hr : IsNormalizedReward r) (s : S) (a : A) :
    r s a ≤ 1 := ((isNormalizedReward_iff.mp hr) s a).2

/-- Policy interior-domain assumption. -/
def IsPolicyInteriorDom (h : (A → ℝ) → EReal) (π : S → PMF A) : Prop :=
  ∀ s : S, (π s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤}

lemma isPolicyInteriorDom_def (h : (A → ℝ) → EReal) (π : S → PMF A) :
    IsPolicyInteriorDom h π =
      ∀ s : S, (π s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤} := by
  unfold IsPolicyInteriorDom; rfl

@[simp, grind =] lemma isPolicyInteriorDom_iff {h : (A → ℝ) → EReal} {π : S → PMF A} :
    IsPolicyInteriorDom h π ↔
      ∀ s : S, (π s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤} := by
  unfold IsPolicyInteriorDom; rfl

/-- Statewise regularizer evaluation $h^\pi(s) := h(\pi(\cdot \mid s))$. -/
def regPolicyVal (h : (A → ℝ) → EReal) (π : S → PMF A) (s : S) : ℝ :=
  (h (π s).toProbDist).toReal

lemma regPolicyVal_def (h : (A → ℝ) → EReal) (π : S → PMF A) :
    regPolicyVal h π = fun s ↦ (h (π s).toProbDist).toReal := by unfold regPolicyVal; rfl

@[simp, grind =] lemma regPolicyVal_apply (h : (A → ℝ) → EReal) (π : S → PMF A) (s : S) :
    regPolicyVal h π s = (h (π s).toProbDist).toReal := by unfold regPolicyVal; rfl

/-- Regularized effective reward $r_\tau^\pi(s, a) := r(s, a) - \tau h^\pi(s)$. -/
def regReward (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ : ℝ) (π : S → PMF A)
    (s : S) (a : A) : ℝ := r s a - τ * regPolicyVal h π s

lemma regReward_def (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ : ℝ) (π : S → PMF A) :
    regReward r h τ π = fun s a ↦ r s a - τ * regPolicyVal h π s := by unfold regReward; rfl

@[simp, grind =] lemma regReward_apply (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ : ℝ)
    (π : S → PMF A) (s : S) (a : A) :
    regReward r h τ π s a = r s a - τ * regPolicyVal h π s := by unfold regReward; rfl

lemma regReward_zero (r : S → A → ℝ) (h : (A → ℝ) → EReal) (π : S → PMF A) :
    regReward r h 0 π = r := by ext s a; simp

end StandingNotation

section TransitionMatrices
variable {S A : Type*}

/-- State transition matrix $P_{\mathcal{S}}^\pi(s, s') := \sum_a \pi(a \mid s) P(s' \mid s, a)$.
-/
def stateTransitionMatrix [Fintype A] (P : S → A → PMF S) (π : S → PMF A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s a s').toReal

lemma stateTransitionMatrix_def [Fintype A] (P : S → A → PMF S) (π : S → PMF A) :
    stateTransitionMatrix P π =
      Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s a s').toReal := by
  unfold stateTransitionMatrix; rfl

@[simp, grind =] lemma stateTransitionMatrix_apply [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) (s s' : S) :
    stateTransitionMatrix P π s s' = ∑ a : A, (π s a).toReal * (P s a s').toReal := by
  unfold stateTransitionMatrix; rfl

theorem isStochasticMatrix_stateTransitionMatrix [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) : IsStochasticMatrix (stateTransitionMatrix P π) := by
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  simp only [stateTransitionMatrix_apply]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

theorem stateTransitionMatrix_mulVec [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (v : S → ℝ) (s : S) :
    (stateTransitionMatrix P π *ᵥ v) s =
      ∑ a : A, (π s a).toReal * ∑ s' : S, (P s a s').toReal * v s' := by
  simp only [Matrix.mulVec, dotProduct, stateTransitionMatrix_apply, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact sum_congr rfl fun s' _ ↦ mul_assoc _ _ _

theorem vecMul_stateTransitionMatrix [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (μ : S → ℝ) (s' : S) :
    (μ ᵥ* stateTransitionMatrix P π) s' =
      ∑ s : S, μ s * ∑ a : A, (π s a).toReal * (P s a s').toReal := by
  simp [Matrix.vecMul, dotProduct, stateTransitionMatrix_apply]

@[simp] lemma stateTransitionMatrix_pure [Fintype A] (P : S → A → PMF S) (d : S → A) :
    stateTransitionMatrix P (fun s ↦ PMF.pure (d s)) =
      Matrix.of fun s s' ↦ (P s (d s) s').toReal := by
  classical ext s s'; simp [PMF.pure_apply, apply_ite ENNReal.toReal]

theorem isProbDist_vecMul_of_isStochasticMatrix [Fintype S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {μ : S → ℝ} (hμ : IsProbDist μ) : IsProbDist (μ ᵥ* M) := by
  refine ⟨fun s' ↦ sum_nonneg fun s _ ↦ mul_nonneg (hμ.nonneg s) (hM.nonneg s s'), ?_⟩
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hM.row_sum, mul_one, hμ.sum_eq_one]

theorem isStochasticMatrix_pow_stateTransitionMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (t : ℕ) :
    IsStochasticMatrix (stateTransitionMatrix P π ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ t ih => rw [pow_succ']; exact (isStochasticMatrix_stateTransitionMatrix P π).mul ih

theorem isProbDist_vecMul_pow_stateTransitionMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) {μ : S → ℝ} (hμ : IsProbDist μ) (t : ℕ) :
    IsProbDist (μ ᵥ* stateTransitionMatrix P π ^ t) :=
  isProbDist_vecMul_of_isStochasticMatrix (isStochasticMatrix_pow_stateTransitionMatrix P π t) hμ

/-- State-action transition matrix $P_{\mathcal{S}\times\mathcal{A}}^\pi((s,a),(s',a'))$. -/
def stateActionTransitionMatrix (P : S → A → PMF S) (π : S → PMF A) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal

lemma stateActionTransitionMatrix_def (P : S → A → PMF S) (π : S → PMF A) :
    stateActionTransitionMatrix P π =
      Matrix.of fun sa sa' ↦ (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := by
  unfold stateActionTransitionMatrix; rfl

@[simp, grind =] lemma stateActionTransitionMatrix_apply (P : S → A → PMF S) (π : S → PMF A)
    (sa sa' : S × A) : stateActionTransitionMatrix P π sa sa' =
      (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := by
  unfold stateActionTransitionMatrix; rfl

theorem isStochasticMatrix_stateActionTransitionMatrix [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) :
    IsStochasticMatrix (stateActionTransitionMatrix P π) := by
  refine ⟨fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun sa ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [stateActionTransitionMatrix_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

theorem stateActionTransitionMatrix_mulVec_eq_saTransitionOp [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (Q : S × A → ℝ) :
    stateActionTransitionMatrix P π *ᵥ Q = saTransitionOp P π Q := by
  ext sa; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, saTransitionOp_apply, mul_assoc]

theorem isStationaryMeasure_stateActionTransitionMatrix [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) {ν : S → ℝ}
    (hν : IsStationaryMeasure (stateTransitionMatrix P π) ν) :
    IsStationaryMeasure (stateActionTransitionMatrix P π)
      (fun sa ↦ ν sa.1 * (π sa.1 sa.2).toReal) := by
  rw [isStationaryMeasure_iff] at hν ⊢; ext ⟨s', a'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, stateActionTransitionMatrix_apply]
  have hrow : ∑ s : S, ∑ a : A, ν s * (π s a).toReal * ((P s a s').toReal * (π s' a').toReal) =
      (∑ s : S, ν s * ∑ a : A, (π s a).toReal * (P s a s').toReal) * (π s' a').toReal := by
    rw [Finset.sum_mul]; refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact sum_congr rfl fun a _ ↦ by ring
  rw [hrow, ← vecMul_stateTransitionMatrix, hν]

end TransitionMatrices

/-! ### 2. Regularized Policy Bellman Operators, Fixed Points, and Series -/

section ContractionHelpers
variable {X : Type*} [Fintype X]

private lemma norm_op_sub_le_of_mono_add_const {T : (X → ℝ) → (X → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : X → ℝ) (c : ℝ), T (v + Function.const X c) = T v + Function.const X (γ * c))
    (v w : X → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun x ↦ ?_
  have hle (u₁ u₂ : X → ℝ) : u₁ ≤ u₂ + Function.const X ‖u₁ - u₂‖ := fun y ↦ by
    have hn := norm_le_pi_norm (u₁ - u₂) y
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (u₁ y - u₂ y)]
  have hup := hmono (hle v w) x; have hlo := hmono (hle w v) x
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo; rw [norm_sub_rev] at hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : X → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ by
    change dist (T v) (T w) ≤ γ * dist v w
    simpa only [dist_eq_norm] using hnorm v w⟩

private lemma fixedPoint_le_of_op_le {T : (X → ℝ) → (X → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : X → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun x ↦ le_of_tendsto'
    ((continuous_apply x).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n x

private lemma le_fixedPoint_of_le_op {T : (X → ℝ) → (X → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : X → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun x ↦ ge_of_tendsto'
    ((continuous_apply x).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n x

private lemma norm_sub_fixedPoint_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) (v : X → ℝ) :
    ‖v - hf.fixedPoint T‖ ≤ ‖T v - v‖ / (1 - γ) := by
  have h := hf.apriori_dist_iterate_fixedPoint_le v 0
  rwa [Function.iterate_zero_apply, pow_zero, mul_one, dist_eq_norm, dist_comm v (T v),
    dist_eq_norm] at h

end ContractionHelpers

section RegPolicyBellman
variable {S A : Type*} [Fintype S] [Fintype A]
  (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)

/-- Regularized state-value Bellman operator $\mathcal{T}_\tau^\pi V$. -/
def regBellmanOp (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) : S → ℝ :=
  fun s ↦ (∑ a : A, (π s a).toReal * bellmanActionVal P r γ V s a) - τ * regPolicyVal h π s

lemma regBellmanOp_def (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) :
    regBellmanOp P r h τ γ π V = fun s ↦
      (∑ a : A, (π s a).toReal * bellmanActionVal P r γ V s a) - τ * regPolicyVal h π s := by
  unfold regBellmanOp; rfl

@[simp, grind =] lemma regBellmanOp_apply (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) (s : S) :
    regBellmanOp P r h τ γ π V s =
      (∑ a : A, (π s a).toReal * bellmanActionVal P r γ V s a) - τ * regPolicyVal h π s := by
  unfold regBellmanOp; rfl

theorem regBellmanOp_eq_randPolicyBellmanOp (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) :
    regBellmanOp P r h τ γ π V = randPolicyBellmanOp P (regReward r h τ π) γ π V := by
  ext s
  simp only [regBellmanOp_apply, randPolicyBellmanOp_apply, bellmanActionVal_def, regReward_apply]
  have hsplit : ∑ a : A, (π s a).toReal *
      (r s a - τ * regPolicyVal h π s + γ * ∑ s' : S, (P s a s').toReal * V s') =
      ∑ a : A, (π s a).toReal * (r s a + γ * ∑ s' : S, (P s a s').toReal * V s') -
        ∑ a : A, (π s a).toReal * (τ * regPolicyVal h π s) := by
    rw [← Finset.sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
  rw [hsplit, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

theorem regBellmanOp_eq_matrix (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) (s : S) :
    regBellmanOp P r h τ γ π V s = (∑ a : A, (π s a).toReal * r s a) +
      γ * (stateTransitionMatrix P π *ᵥ V) s - τ * regPolicyVal h π s := by
  simp only [regBellmanOp_apply, bellmanActionVal_def, mul_add, Finset.sum_add_distrib,
    stateTransitionMatrix_mulVec, Finset.mul_sum]
  congr 1; congr 1; exact sum_congr rfl fun a _ ↦ by ring

lemma regBellmanOp_zero (γ : ℝ) (π : S → PMF A) (V : S → ℝ) :
    regBellmanOp P r h 0 γ π V = randPolicyBellmanOp P r γ π V := by
  rw [regBellmanOp_eq_randPolicyBellmanOp, regReward_zero]

theorem regBellmanOp_mono (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (regBellmanOp P r h τ γ π) := fun _ _ hVW ↦ by
  simp_rw [regBellmanOp_eq_randPolicyBellmanOp]
  exact randPolicyBellmanOp_mono P (regReward r h τ π) hγ₀ π hVW

theorem regBellmanOp_add_const (τ γ : ℝ) (π : S → PMF A) (V : S → ℝ) (c : ℝ) :
    regBellmanOp P r h τ γ π (V + Function.const S c) =
      regBellmanOp P r h τ γ π V + Function.const S (γ * c) := by
  simp_rw [regBellmanOp_eq_randPolicyBellmanOp]
  exact randPolicyBellmanOp_add_const P (regReward r h τ π) γ π V c

theorem norm_regBellmanOp_sub_le (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (V W : S → ℝ) :
    ‖regBellmanOp P r h τ γ π V - regBellmanOp P r h τ γ π W‖ ≤ γ * ‖V - W‖ := by
  simp_rw [regBellmanOp_eq_randPolicyBellmanOp]
  exact norm_randPolicyBellmanOp_sub_le P (regReward r h τ π) hγ₀ π V W

theorem contractingWith_regBellmanOp (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (regBellmanOp P r h τ γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_regBellmanOp_sub_le P r h τ hγ₀ π)

/-- Regularized state-value function $V_\tau^\pi$. -/
def regPolicyValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → ℝ :=
  randPolicyValue P (regReward r h τ π) hγ₀ hγ₁ π

lemma regPolicyValue_def (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    regPolicyValue P r h τ hγ₀ hγ₁ π = randPolicyValue P (regReward r h τ π) hγ₀ hγ₁ π := by
  unfold regPolicyValue; rfl

@[simp, grind =] theorem regBellmanOp_regPolicyValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    regBellmanOp P r h τ γ π (regPolicyValue P r h τ hγ₀ hγ₁ π) =
      regPolicyValue P r h τ hγ₀ hγ₁ π := by
  rw [regBellmanOp_eq_randPolicyBellmanOp, regPolicyValue_def]
  exact randPolicyBellmanOp_randPolicyValue P (regReward r h τ π) hγ₀ hγ₁ π

theorem regPolicyValue_unique (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {V : S → ℝ} (hV : regBellmanOp P r h τ γ π V = V) : V = regPolicyValue P r h τ hγ₀ hγ₁ π := by
  rw [regBellmanOp_eq_randPolicyBellmanOp] at hV
  exact randPolicyValue_unique P (regReward r h τ π) hγ₀ hγ₁ π hV

theorem regPolicyValue_le_of_regBellmanOp_le (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {V : S → ℝ} (hV : regBellmanOp P r h τ γ π V ≤ V) :
    regPolicyValue P r h τ hγ₀ hγ₁ π ≤ V := by
  rw [regBellmanOp_eq_randPolicyBellmanOp] at hV
  exact randPolicyValue_le_of_randPolicyBellmanOp_le P (regReward r h τ π) hγ₀ hγ₁ π hV

theorem le_regPolicyValue_of_le_regBellmanOp (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {V : S → ℝ} (hV : V ≤ regBellmanOp P r h τ γ π V) :
    V ≤ regPolicyValue P r h τ hγ₀ hγ₁ π := by
  rw [regBellmanOp_eq_randPolicyBellmanOp] at hV
  exact le_randPolicyValue_of_le_randPolicyBellmanOp P (regReward r h τ π) hγ₀ hγ₁ π hV

lemma regPolicyValue_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    regPolicyValue P r h 0 hγ₀ hγ₁ π = randPolicyValue P r hγ₀ hγ₁ π := by
  rw [regPolicyValue_def, regReward_zero]

/-- Distribution-averaged regularized value $V_\tau^\pi(\mu) := \sum_s \mu(s)\,V_\tau^\pi(s)$. -/
def regPolicyDistValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (μ : PMF S) : ℝ :=
  ∑ s : S, (μ s).toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s

lemma regPolicyDistValue_def (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (μ : PMF S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ π μ =
      ∑ s : S, (μ s).toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s := by
  unfold regPolicyDistValue; rfl

@[simp, grind =] lemma regPolicyDistValue_apply (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (μ : PMF S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ π μ =
      ∑ s : S, (μ s).toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s := by
  unfold regPolicyDistValue; rfl

lemma regPolicyDistValue_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (μ : PMF S) :
    regPolicyDistValue P r h 0 hγ₀ hγ₁ π μ =
      ∑ s : S, (μ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s := by
  simp [regPolicyValue_zero]

/-- Infinite-horizon Neumann series representation of `regPolicyValue`. -/
theorem regPolicyValue_eq_tsum [DecidableEq S] (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    regPolicyValue P r h τ hγ₀ hγ₁ π s =
      ∑' t : ℕ, γ ^ t * ((stateTransitionMatrix P π ^ t) *ᵥ
        (fun s' ↦ ∑ a' : A, (π s' a').toReal * regReward r h τ π s' a')) s := by
  let rπ : S → ℝ := fun s' ↦ ∑ a' : A, (π s' a').toReal * regReward r h τ π s' a'
  let M : Matrix S S ℝ := stateTransitionMatrix P π
  have hbd (t : ℕ) (u : S) : |((M ^ t) *ᵥ rπ) u| ≤ ‖rπ‖ := by
    have hst := isStochasticMatrix_pow_stateTransitionMatrix P π t
    calc |∑ s' : S, (M ^ t) u s' * rπ s'|
        ≤ ∑ s' : S, |(M ^ t) u s' * rπ s'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (M ^ t) u s' * ‖rπ‖ := Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hst.nonneg u s')]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm rπ s')
            (hst.nonneg u s')
      _ = ‖rπ‖ := by rw [← Finset.sum_mul, hst.row_sum u, one_mul]
  have hsum (u : S) : Summable (fun t : ℕ ↦ γ ^ t * ((M ^ t) *ᵥ rπ) u) := by
    refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖rπ‖).of_norm_bounded fun t ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ₀ t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd t u) (pow_nonneg hγ₀ t)
  let Vser : S → ℝ := fun u ↦ ∑' t : ℕ, γ ^ t * ((M ^ t) *ᵥ rπ) u
  suffices hfix : regBellmanOp P r h τ γ π Vser = Vser from
    congr_fun (regPolicyValue_unique P r h τ hγ₀ hγ₁ π hfix).symm s
  ext u
  have hmv : (M *ᵥ Vser) u = ∑' t : ℕ, γ ^ t * ((M ^ (t + 1)) *ᵥ rπ) u := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Vser, ← tsum_mul_left, ← (Summable.tsum_finsetSum fun s' _ ↦ (hsum s').mul_left _)]
    refine tsum_congr fun t ↦ ?_
    calc ∑ s' : S, M u s' * (γ ^ t * ((M ^ t) *ᵥ rπ) s')
        = γ ^ t * (M *ᵥ ((M ^ t) *ᵥ rπ)) u := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = γ ^ t * ((M ^ (t + 1)) *ᵥ rπ) u := by rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hrπ_eq : rπ u = (∑ a : A, (π u a).toReal * r u a) - τ * regPolicyVal h π u := by
    simp only [rπ, regReward_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  have hVser : Vser u = rπ u + γ * ∑' t : ℕ, γ ^ t * ((M ^ (t + 1)) *ᵥ rπ) u := by
    dsimp only [Vser]
    rw [(hsum u).tsum_eq_zero_add, pow_zero, pow_zero, one_mul, Matrix.one_mulVec,
      ← tsum_mul_left]
    exact congrArg (rπ u + ·) (tsum_congr fun t ↦ by rw [pow_succ']; ring)
  rw [regBellmanOp_eq_matrix, hmv, hVser, hrπ_eq]; ring

/-- Regularized state-action Bellman operator $\mathcal{F}_\tau^\pi Q$. -/
def regQBellmanOp (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal P r γ
    (fun s' ↦ (∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s') sa.1 sa.2

lemma regQBellmanOp_def (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) :
    regQBellmanOp P r h τ γ π Q = fun sa ↦ bellmanActionVal P r γ
      (fun s' ↦ (∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s')
      sa.1 sa.2 := by unfold regQBellmanOp; rfl

@[simp, grind =] lemma regQBellmanOp_apply (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ)
    (sa : S × A) : regQBellmanOp P r h τ γ π Q sa = bellmanActionVal P r γ
      (fun s' ↦ (∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s')
      sa.1 sa.2 := by unfold regQBellmanOp; rfl

theorem regQBellmanOp_eq_saTransitionOp (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ)
    (sa : S × A) :
    regQBellmanOp P r h τ γ π Q sa = r sa.1 sa.2 + γ * saTransitionOp P π Q sa -
      τ * γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * regPolicyVal h π s' := by
  rw [regQBellmanOp_apply, bellmanActionVal_def, saTransitionOp_apply]
  have hsum : ∑ s' : S, (P sa.1 sa.2 s').toReal *
      ((∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s') =
      (∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * Q (s', a')) -
        τ * ∑ s' : S, (P sa.1 sa.2 s').toReal * regPolicyVal h π s' := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
    · exact sum_congr rfl fun s' _ ↦ sum_congr rfl fun a' _ ↦ by ring
    · exact sum_congr rfl fun s' _ ↦ by ring
  rw [hsum]; ring

private lemma regQBellmanOp_eq_randPolicyQBellmanOp (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) :
    regQBellmanOp P r h τ γ π Q = randPolicyQBellmanOp P
      (fun s a ↦ r s a - τ * γ * ∑ s' : S, (P s a s').toReal * regPolicyVal h π s') γ π Q := by
  ext sa
  rw [regQBellmanOp_eq_saTransitionOp, randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp]
  simp only [Pi.add_apply, Pi.smul_apply, Function.uncurry_def, smul_eq_mul]; ring

lemma regQBellmanOp_zero (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) :
    regQBellmanOp P r h 0 γ π Q = randPolicyQBellmanOp P r γ π Q := by
  ext sa
  rw [regQBellmanOp_eq_saTransitionOp, randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp]
  simp [Function.uncurry_def]

theorem regQBellmanOp_mono (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (regQBellmanOp P r h τ γ π) := fun _ _ hQ ↦ by
  simp_rw [regQBellmanOp_eq_randPolicyQBellmanOp]
  exact randPolicyQBellmanOp_mono P _ hγ₀ π hQ

theorem regQBellmanOp_add_const (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) (c : ℝ) :
    regQBellmanOp P r h τ γ π (Q + Function.const (S × A) c) =
      regQBellmanOp P r h τ γ π Q + Function.const (S × A) (γ * c) := by
  simp_rw [regQBellmanOp_eq_randPolicyQBellmanOp]
  exact randPolicyQBellmanOp_add_const P _ γ π Q c

theorem norm_regQBellmanOp_sub_le (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A)
    (Q₁ Q₂ : S × A → ℝ) :
    ‖regQBellmanOp P r h τ γ π Q₁ - regQBellmanOp P r h τ γ π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  simp_rw [regQBellmanOp_eq_randPolicyQBellmanOp]
  exact norm_randPolicyQBellmanOp_sub_le P _ hγ₀ π Q₁ Q₂

theorem contractingWith_regQBellmanOp (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (regQBellmanOp P r h τ γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_regQBellmanOp_sub_le P r h τ hγ₀ π)

/-- Regularized action-value function $Q_\tau^\pi$. -/
def regPolicyQValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S × A → ℝ :=
  (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π).fixedPoint (regQBellmanOp P r h τ γ π)

lemma regPolicyQValue_def (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    regPolicyQValue P r h τ hγ₀ hγ₁ π =
      (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π).fixedPoint
        (regQBellmanOp P r h τ γ π) := by unfold regPolicyQValue; rfl

@[simp, grind =] theorem regQBellmanOp_regPolicyQValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    regQBellmanOp P r h τ γ π (regPolicyQValue P r h τ hγ₀ hγ₁ π) =
      regPolicyQValue P r h τ hγ₀ hγ₁ π :=
  (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π).fixedPoint_isFixedPt

theorem regPolicyQValue_unique (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {Q : S × A → ℝ} (hQ : regQBellmanOp P r h τ γ π Q = Q) :
    Q = regPolicyQValue P r h τ hγ₀ hγ₁ π :=
  (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π).fixedPoint_unique hQ

theorem regPolicyQValue_le_of_regQBellmanOp_le (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {Q : S × A → ℝ} (hQ : regQBellmanOp P r h τ γ π Q ≤ Q) :
    regPolicyQValue P r h τ hγ₀ hγ₁ π ≤ Q :=
  fixedPoint_le_of_op_le (regQBellmanOp_mono P r h τ hγ₀ π)
    (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π) hQ

theorem le_regPolicyQValue_of_le_regQBellmanOp (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {Q : S × A → ℝ} (hQ : Q ≤ regQBellmanOp P r h τ γ π Q) :
    Q ≤ regPolicyQValue P r h τ hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (regQBellmanOp_mono P r h τ hγ₀ π)
    (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π) hQ

theorem norm_sub_regPolicyQValue_le (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (Q : S × A → ℝ) :
    ‖Q - regPolicyQValue P r h τ hγ₀ hγ₁ π‖ ≤ ‖regQBellmanOp P r h τ γ π Q - Q‖ / (1 - γ) :=
  norm_sub_fixedPoint_le hγ₀ (contractingWith_regQBellmanOp P r h τ hγ₀ hγ₁ π) Q

lemma regPolicyQValue_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    regPolicyQValue P r h 0 hγ₀ hγ₁ π = randPolicyQValue P r hγ₀ hγ₁ π := by
  symm; apply regPolicyQValue_unique
  rw [regQBellmanOp_zero, randPolicyQBellmanOp_randPolicyQValue]

theorem regPolicyQValue_eq_bellmanActionVal (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (sa : S × A) :
    regPolicyQValue P r h τ hγ₀ hγ₁ π sa =
      bellmanActionVal P r γ (regPolicyValue P r h τ hγ₀ hγ₁ π) sa.1 sa.2 := by
  have hfix : regQBellmanOp P r h τ γ π
      (fun x ↦ bellmanActionVal P r γ (regPolicyValue P r h τ hγ₀ hγ₁ π) x.1 x.2) =
      fun x ↦ bellmanActionVal P r γ (regPolicyValue P r h τ hγ₀ hγ₁ π) x.1 x.2 := by
    ext x; rw [regQBellmanOp_apply, ← regBellmanOp_def, regBellmanOp_regPolicyValue]
  exact congr_fun (regPolicyQValue_unique P r h τ hγ₀ hγ₁ π hfix).symm sa

theorem regPolicyValue_eq_sum_regPolicyQValue (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    regPolicyValue P r h τ hγ₀ hγ₁ π s =
      (∑ a : A, (π s a).toReal * regPolicyQValue P r h τ hγ₀ hγ₁ π (s, a)) -
        τ * regPolicyVal h π s := by
  simp_rw [regPolicyQValue_eq_bellmanActionVal P r h τ hγ₀ hγ₁ π (s, _)]
  rw [← regBellmanOp_apply, regBellmanOp_regPolicyValue]

/-- Infinite-horizon Neumann series representation of $Q_\tau^\pi$. -/
theorem regPolicyQValue_eq_tsum (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (sa : S × A) :
    regPolicyQValue P r h τ hγ₀ hγ₁ π sa = r sa.1 sa.2 +
      ∑' t : ℕ, γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1]
        (fun x ↦ regReward r h τ π x.1 x.2)) sa := by
  let f : S × A → ℝ := fun x ↦ regReward r h τ π x.1 x.2
  have hsum := summable_pow_mul_iterate_saTransitionOp P hγ₀ hγ₁ π f
  have hsum₁ (x : S × A) :
      Summable (fun t : ℕ ↦ γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1] f) x) :=
    (hsum x).comp_injective Nat.succ_injective
  let Qtail : S × A → ℝ := fun y ↦ ∑' t : ℕ, γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1] f) y
  let Qser : S × A → ℝ := fun x ↦ r x.1 x.2 + Qtail x
  suffices hfix : regQBellmanOp P r h τ γ π Qser = Qser from
    congr_fun (regPolicyQValue_unique P r h τ hγ₀ hγ₁ π hfix).symm sa
  ext x
  let hVec : S × A → ℝ := fun y ↦ regPolicyVal h π y.1
  have hQser : Qser = Function.uncurry r + Qtail := by ext y; simp [Qser, Function.uncurry_def]
  have hhVec : saTransitionOp P π hVec x =
      ∑ s' : S, (P x.1 x.2 s').toReal * regPolicyVal h π s' := by
    rw [saTransitionOp_apply]; refine sum_congr rfl fun s' _ ↦ ?_
    calc ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal * hVec (s', a')
        = (P x.1 x.2 s').toReal * (∑ a' : A, (π s' a').toReal) * regPolicyVal h π s' := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (P x.1 x.2 s').toReal * regPolicyVal h π s' := by rw [PMF.sum_toReal_eq_one, mul_one]
  have hf_eq : f = Function.uncurry r - τ • hVec := by
    ext y; simp [f, hVec, regReward_apply, Function.uncurry_def]
  have htail_step : saTransitionOp P π Qtail x =
      ∑' t : ℕ, γ ^ (t + 1) * ((saTransitionOp P π)^[t + 2] f) x := by
    rw [saTransitionOp_apply]; simp_rw [Qtail, ← tsum_mul_left]
    have hinter (s' : S) :
        (∑ a' : A, ∑' t : ℕ, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1] f) (s', a'))) =
        ∑' t : ℕ, ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1] f) (s', a')) :=
      (Summable.tsum_finsetSum fun a' _ ↦ (hsum₁ (s', a')).mul_left _).symm
    simp_rw [hinter]
    rw [← Summable.tsum_finsetSum fun s' _ ↦
      summable_sum fun a' _ ↦ (hsum₁ (s', a')).mul_left _]
    refine tsum_congr fun t ↦ ?_
    calc ∑ s' : S, ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ (t + 1) * ((saTransitionOp P π)^[t + 1] f) (s', a'))
        = γ ^ (t + 1) * ∑ s' : S, ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
            ((saTransitionOp P π)^[t + 1] f) (s', a') := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = γ ^ (t + 1) * ((saTransitionOp P π)^[t + 2] f) x := by
          conv_rhs => rw [Function.iterate_succ_apply', saTransitionOp_apply]
  have hlin : saTransitionOp P π (Function.uncurry r) x - τ * saTransitionOp P π hVec x =
      ((saTransitionOp P π)^[1] f) x := by
    rw [Function.iterate_one, hf_eq, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcomb : γ * ((saTransitionOp P π)^[1] f) x +
      ∑' t : ℕ, γ * (γ ^ (t + 1) * ((saTransitionOp P π)^[t + 2] f) x) = Qtail x := by
    symm; dsimp only [Qtail]; rw [(hsum₁ x).tsum_eq_zero_add, zero_add, pow_one]
    exact congrArg (γ * ((saTransitionOp P π)^[1] f) x + ·)
      (tsum_congr fun t ↦ by rw [pow_succ']; ring)
  rw [regQBellmanOp_eq_saTransitionOp, hQser, map_add, Pi.add_apply, ← hhVec, htail_step,
    mul_add, ← tsum_mul_left, Pi.add_apply, Function.uncurry_apply_pair]
  have hid : γ * ((saTransitionOp P π)^[1] f) x =
      γ * saTransitionOp P π (Function.uncurry r) x - τ * γ * saTransitionOp P π hVec x := by
    rw [← hlin]; ring
  linarith [hid, hcomb]

end RegPolicyBellman

/-! ### 3. Optimal Regularized Bellman Operators and Optimal Policy -/

section RegOptBellman
variable {S A : Type*} [Fintype S] [Fintype A]
  (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)

/-- Optimal regularized state-value Bellman operator $\mathcal{T}_\tau$. -/
def regOptBellmanOp (τ γ : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s ↦ sSup ((fun p : A → ℝ ↦
    (∑ a : A, p a * bellmanActionVal P r γ V s a) - τ * (h p).toReal) ''
      {p : A → ℝ | IsProbDist p})

lemma regOptBellmanOp_def (τ γ : ℝ) (V : S → ℝ) :
    regOptBellmanOp P r h τ γ V = fun s ↦ sSup ((fun p : A → ℝ ↦
      (∑ a : A, p a * bellmanActionVal P r γ V s a) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) := by unfold regOptBellmanOp; rfl

@[simp, grind =] lemma regOptBellmanOp_apply (τ γ : ℝ) (V : S → ℝ) (s : S) :
    regOptBellmanOp P r h τ γ V s = sSup ((fun p : A → ℝ ↦
      (∑ a : A, p a * bellmanActionVal P r γ V s a) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) := by unfold regOptBellmanOp; rfl

/-- Optimal regularized action-value Bellman operator $\mathcal{F}_\tau$. -/
def regOptQBellmanOp (τ γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal P r γ (fun s' ↦ sSup ((fun p : A → ℝ ↦
    (∑ a' : A, p a' * Q (s', a')) - τ * (h p).toReal) ''
      {p : A → ℝ | IsProbDist p})) sa.1 sa.2

lemma regOptQBellmanOp_def (τ γ : ℝ) (Q : S × A → ℝ) :
    regOptQBellmanOp P r h τ γ Q = fun sa ↦ bellmanActionVal P r γ (fun s' ↦ sSup ((fun p : A → ℝ ↦
      (∑ a' : A, p a' * Q (s', a')) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p})) sa.1 sa.2 := by unfold regOptQBellmanOp; rfl

@[simp, grind =] lemma regOptQBellmanOp_apply (τ γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    regOptQBellmanOp P r h τ γ Q sa = bellmanActionVal P r γ (fun s' ↦ sSup ((fun p : A → ℝ ↦
      (∑ a' : A, p a' * Q (s', a')) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p})) sa.1 sa.2 := by unfold regOptQBellmanOp; rfl

private lemma lowerSemicontinuousOn_regObj {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (g : A → ℝ) :
    LowerSemicontinuousOn (fun p : A → ℝ ↦ τ * (h p).toReal + -(∑ a : A, p a * g a))
      {p : A → ℝ | IsProbDist p} := by
  have hlsc_h : LowerSemicontinuousOn (fun p : A → ℝ ↦ τ * (h p).toReal)
      {p : A → ℝ | IsProbDist p} := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simpa only [zero_mul] using continuousOn_const.lowerSemicontinuousOn
    · intro x hx y hy
      have hx_lt : ((y / τ : ℝ) : EReal) < h x := by
        rw [← EReal.coe_toReal (hh.mem_effDom_of_isProbDist hx) (hh.ne_bot x),
          EReal.coe_lt_coe_iff, div_lt_iff₀ hτ_pos]; linarith
      filter_upwards [nhdsWithin_le_nhds (hh.lowerSemicontinuous x (y / τ) hx_lt),
        self_mem_nhdsWithin] with z hz₁ hz₂
      change ((y / τ : ℝ) : EReal) < h z at hz₁
      rw [← EReal.coe_toReal (hh.mem_effDom_of_isProbDist hz₂) (hh.ne_bot z),
        EReal.coe_lt_coe_iff, div_lt_iff₀ hτ_pos] at hz₁; linarith
  have hcont : Continuous (fun p : A → ℝ ↦ -(∑ a : A, p a * g a)) := by fun_prop
  exact hlsc_h.add hcont.continuousOn.lowerSemicontinuousOn

theorem exists_isMaxOn_regActionObj [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (g : A → ℝ) :
    ∃ pStar : A → ℝ, IsProbDist pStar ∧
      IsMaxOn (fun p : A → ℝ ↦ (∑ a : A, p a * g a) - τ * (h p).toReal)
        {p : A → ℝ | IsProbDist p} pStar := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hclosed : IsClosed {p : A → ℝ | IsProbDist p} := by
    have heq : {p : A → ℝ | IsProbDist p} =
        (⋂ a : A, {p : A → ℝ | 0 ≤ p a}) ∩ {p : A → ℝ | ∑ a : A, p a = 1} := by
      ext p; simp [isProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hcompact : IsCompact {p : A → ℝ | IsProbDist p} :=
    (isCompact_univ_pi fun _ : A ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hclosed (simplexUnitHypercube_def A ▸ isProbDist_subset_simplexUnitHypercube A)
  obtain ⟨pStar, hpStar, hmin⟩ := (lowerSemicontinuousOn_regObj hh hτ g).exists_isMinOn
    ⟨simplexUnitVec a₀, isProbDist_simplexUnitVec a₀⟩ hcompact
  refine ⟨pStar, hpStar, isMaxOn_iff.mpr fun p hp ↦ ?_⟩
  have hle := isMinOn_iff.mp hmin p hp
  linarith

private lemma csSup_regActionObj_eq_of_isMaxOn {h : (A → ℝ) → EReal} {τ : ℝ} {g pStar : A → ℝ}
    (hpStar : IsProbDist pStar)
    (hmax : IsMaxOn (fun p : A → ℝ ↦ (∑ a : A, p a * g a) - τ * (h p).toReal)
      {p : A → ℝ | IsProbDist p} pStar) :
    sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * g a) - τ * (h p).toReal) ''
      {p : A → ℝ | IsProbDist p}) = (∑ a : A, pStar a * g a) - τ * (h pStar).toReal :=
  IsGreatest.csSup_eq
    ⟨⟨pStar, hpStar, rfl⟩, fun _ ⟨p, hp, hy⟩ ↦ by rw [← hy]; exact isMaxOn_iff.mp hmax p hp⟩

private lemma bddAbove_regActionObj [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (g : A → ℝ) :
    BddAbove ((fun p : A → ℝ ↦ (∑ a : A, p a * g a) - τ * (h p).toReal) ''
      {p : A → ℝ | IsProbDist p}) := by
  obtain ⟨pStar, _, hmax⟩ := exists_isMaxOn_regActionObj hh hτ g
  exact ⟨_, fun _ ⟨p, hp, hy⟩ ↦ by rw [← hy]; exact isMaxOn_iff.mp hmax p hp⟩

private lemma sSup_regActionObj_zero [Nonempty A] (h : (A → ℝ) → EReal) (g : A → ℝ) :
    sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * g a) - 0 * (h p).toReal) ''
      {p : A → ℝ | IsProbDist p}) = Finset.univ.sup' Finset.univ_nonempty g := by
  obtain ⟨aStar, -, haStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  refine IsGreatest.csSup_eq ⟨⟨simplexUnitVec aStar, isProbDist_simplexUnitVec aStar, ?_⟩, ?_⟩
  · simp only [zero_mul, sub_zero, haStar]
    rw [Finset.sum_eq_single aStar (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  · rintro _ ⟨p, hp, rfl⟩; simp only [zero_mul, sub_zero]
    calc ∑ a : A, p a * g a
        ≤ ∑ a : A, p a * Finset.univ.sup' Finset.univ_nonempty g :=
          sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' g (mem_univ a)) (hp.nonneg a)
      _ = Finset.univ.sup' Finset.univ_nonempty g := by
          rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

private lemma sSup_regActionObj_mono [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {g₁ g₂ : A → ℝ} (hg : g₁ ≤ g₂) :
    sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * g₁ a) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) ≤
      sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * g₂ a) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) := by
  obtain ⟨pStar, hpStar, hmax⟩ := exists_isMaxOn_regActionObj hh hτ g₁
  rw [csSup_regActionObj_eq_of_isMaxOn hpStar hmax]
  refine le_trans ?_ (le_csSup (bddAbove_regActionObj hh hτ g₂) ⟨pStar, hpStar, rfl⟩)
  dsimp only; gcongr with a
  · exact hpStar.nonneg a
  · exact hg a

private lemma sSup_regActionObj_add_const [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (g : A → ℝ) (c : ℝ) :
    sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * (g a + c)) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) =
      sSup ((fun p : A → ℝ ↦ (∑ a : A, p a * g a) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p}) + c := by
  obtain ⟨pStar, hpStar, hmax⟩ := exists_isMaxOn_regActionObj hh hτ g
  have hshift (p : A → ℝ) (hp : IsProbDist p) :
      (∑ a : A, p a * (g a + c)) - τ * (h p).toReal =
      ((∑ a : A, p a * g a) - τ * (h p).toReal) + c := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]; ring
  have hmax' : IsMaxOn (fun p : A → ℝ ↦ (∑ a : A, p a * (g a + c)) - τ * (h p).toReal)
      {p : A → ℝ | IsProbDist p} pStar := isMaxOn_iff.mpr fun p hp ↦ by
    have hle := isMaxOn_iff.mp hmax p hp
    rw [hshift p hp, hshift pStar hpStar]; linarith
  rw [csSup_regActionObj_eq_of_isMaxOn hpStar hmax', hshift pStar hpStar,
    csSup_regActionObj_eq_of_isMaxOn hpStar hmax]

lemma regOptBellmanOp_zero [Nonempty A] (γ : ℝ) (V : S → ℝ) :
    regOptBellmanOp P r h 0 γ V = optBellmanOp P r γ V := by
  ext s; rw [regOptBellmanOp_apply, optBellmanOp_apply, sSup_regActionObj_zero]

lemma regOptQBellmanOp_zero [Nonempty A] (γ : ℝ) (Q : S × A → ℝ) :
    regOptQBellmanOp P r h 0 γ Q = optQBellmanOp P r γ Q := by
  ext sa; rw [regOptQBellmanOp_apply, optQBellmanOp_apply]
  congr 1; ext s'; exact sSup_regActionObj_zero h (fun a' ↦ Q (s', a'))

theorem regBellmanOp_le_regOptBellmanOp [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ) (π : S → PMF A) (V : S → ℝ) :
    regBellmanOp P r h τ γ π V ≤ regOptBellmanOp P r h τ γ V := fun s ↦ by
  rw [regBellmanOp_apply, regPolicyVal_apply, regOptBellmanOp_apply]
  exact le_csSup (bddAbove_regActionObj hh hτ _)
    ⟨(π s).toProbDist, (π s).isProbDist_toProbDist, rfl⟩

theorem regQBellmanOp_le_regOptQBellmanOp [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (π : S → PMF A) (Q : S × A → ℝ) :
    regQBellmanOp P r h τ γ π Q ≤ regOptQBellmanOp P r h τ γ Q := fun sa ↦ by
  refine bellmanActionVal_mono P r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  rw [regPolicyVal_apply]
  exact le_csSup (bddAbove_regActionObj hh hτ _)
    ⟨(π s').toProbDist, (π s').isProbDist_toProbDist, rfl⟩

theorem regOptBellmanOp_mono [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) : Monotone (regOptBellmanOp P r h τ γ) :=
  fun _ _ hVW s ↦ sSup_regActionObj_mono hh hτ (fun a ↦ bellmanActionVal_mono P r hγ₀ hVW s a)

theorem regOptBellmanOp_add_const [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ) (V : S → ℝ) (c : ℝ) :
    regOptBellmanOp P r h τ γ (V + Function.const S c) =
      regOptBellmanOp P r h τ γ V + Function.const S (γ * c) := by
  ext s
  simpa only [regOptBellmanOp_apply, bellmanActionVal_add_const, Pi.add_apply,
    Function.const_apply] using
      sSup_regActionObj_add_const hh hτ (fun a ↦ bellmanActionVal P r γ V s a) (γ * c)

theorem norm_regOptBellmanOp_sub_le [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (V W : S → ℝ) :
    ‖regOptBellmanOp P r h τ γ V - regOptBellmanOp P r h τ γ W‖ ≤ γ * ‖V - W‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (regOptBellmanOp_mono P r hh hτ hγ₀)
    (regOptBellmanOp_add_const P r hh hτ γ) V W

theorem contractingWith_regOptBellmanOp [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (regOptBellmanOp P r h τ γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_regOptBellmanOp_sub_le P r hh hτ hγ₀)

theorem regOptQBellmanOp_mono [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) : Monotone (regOptQBellmanOp P r h τ γ) :=
  fun _ _ hQ sa ↦ bellmanActionVal_mono P r hγ₀
    (fun s' ↦ sSup_regActionObj_mono hh hτ fun a' ↦ hQ (s', a')) sa.1 sa.2

theorem regOptQBellmanOp_add_const [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ) (Q : S × A → ℝ) (c : ℝ) :
    regOptQBellmanOp P r h τ γ (Q + Function.const (S × A) c) =
      regOptQBellmanOp P r h τ γ Q + Function.const (S × A) (γ * c) := by
  have hsup : (fun s' : S ↦ sSup ((fun p : A → ℝ ↦
      (∑ a' : A, p a' * (Q + Function.const (S × A) c) (s', a')) - τ * (h p).toReal) ''
        {p : A → ℝ | IsProbDist p})) =
      (fun s' : S ↦ sSup ((fun p : A → ℝ ↦
        (∑ a' : A, p a' * Q (s', a')) - τ * (h p).toReal) ''
          {p : A → ℝ | IsProbDist p})) + Function.const S c := by
    ext s'; simpa only [Pi.add_apply, Function.const_apply] using
      sSup_regActionObj_add_const hh hτ (fun a' ↦ Q (s', a')) c
  ext sa
  rw [regOptQBellmanOp_apply, hsup, bellmanActionVal_add_const, Pi.add_apply, Function.const_apply,
    regOptQBellmanOp_apply]

theorem norm_regOptQBellmanOp_sub_le [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖regOptQBellmanOp P r h τ γ Q₁ - regOptQBellmanOp P r h τ γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (regOptQBellmanOp_mono P r hh hτ hγ₀)
    (regOptQBellmanOp_add_const P r hh hτ γ) Q₁ Q₂

theorem contractingWith_regOptQBellmanOp [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (regOptQBellmanOp P r h τ γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_regOptQBellmanOp_sub_le P r hh hτ hγ₀)

/-- Optimal regularized state-value function $V_\tau^*$ solving $\mathcal{T}_\tau V = V$. -/
def regOptValue [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (contractingWith_regOptBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint (regOptBellmanOp P r h τ γ)

lemma regOptValue_def [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptValue P r hh hτ hγ₀ hγ₁ =
      (contractingWith_regOptBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint
        (regOptBellmanOp P r h τ γ) := by unfold regOptValue; rfl

@[simp, grind =] theorem regOptBellmanOp_regOptValue [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptBellmanOp P r h τ γ (regOptValue P r hh hτ hγ₀ hγ₁) =
      regOptValue P r hh hτ hγ₀ hγ₁ :=
  (contractingWith_regOptBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint_isFixedPt

theorem regOptValue_unique [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : S → ℝ}
    (hV : regOptBellmanOp P r h τ γ V = V) : V = regOptValue P r hh hτ hγ₀ hγ₁ :=
  (contractingWith_regOptBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint_unique hV

lemma regOptValue_zero [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {hτ₀ : (0 : ℝ) ≤ 0} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptValue P r hh hτ₀ hγ₀ hγ₁ = optValue P r hγ₀ hγ₁ := by
  symm; apply regOptValue_unique; rw [regOptBellmanOp_zero, optBellmanOp_optValue]

/-- Optimal regularized action-value function $Q_\tau^*$ solving $\mathcal{F}_\tau Q = Q$. -/
def regOptQValue [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_regOptQBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint (regOptQBellmanOp P r h τ γ)

lemma regOptQValue_def [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptQValue P r hh hτ hγ₀ hγ₁ =
      (contractingWith_regOptQBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint
        (regOptQBellmanOp P r h τ γ) := by unfold regOptQValue; rfl

@[simp, grind =] theorem regOptQBellmanOp_regOptQValue [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptQBellmanOp P r h τ γ (regOptQValue P r hh hτ hγ₀ hγ₁) =
      regOptQValue P r hh hτ hγ₀ hγ₁ :=
  (contractingWith_regOptQBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint_isFixedPt

theorem regOptQValue_unique [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : regOptQBellmanOp P r h τ γ Q = Q) : Q = regOptQValue P r hh hτ hγ₀ hγ₁ :=
  (contractingWith_regOptQBellmanOp P r hh hτ hγ₀ hγ₁).fixedPoint_unique hQ

lemma regOptQValue_zero [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {hτ₀ : (0 : ℝ) ≤ 0} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptQValue P r hh hτ₀ hγ₀ hγ₁ = optQValue P r hγ₀ hγ₁ := by
  symm; apply regOptQValue_unique; rw [regOptQBellmanOp_zero, optQBellmanOp_optQValue]

theorem regOptQValue_eq_bellmanActionVal [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) :
    regOptQValue P r hh hτ hγ₀ hγ₁ sa =
      bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) sa.1 sa.2 := by
  have hfix : regOptQBellmanOp P r h τ γ
      (fun x ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) x.1 x.2) =
      fun x ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) x.1 x.2 := by
    ext x; rw [regOptQBellmanOp_apply, ← regOptBellmanOp_def, regOptBellmanOp_regOptValue]
  exact congr_fun (regOptQValue_unique P r hh hτ hγ₀ hγ₁ hfix).symm sa

/-- Canonical optimal regularized stationary policy $\pi_\tau^*$. -/
def regOptPolicy [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → PMF A :=
  fun s ↦ (exists_isMaxOn_regActionObj hh hτ
    (fun a ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a)).choose_spec.1.toPMF

lemma regOptPolicy_def [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regOptPolicy P r hh hτ hγ₀ hγ₁ = fun s ↦ (exists_isMaxOn_regActionObj hh hτ
      (fun a ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a)).choose_spec.1.toPMF :=
  by unfold regOptPolicy; rfl

theorem regOptPolicy_isMaxOn [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    IsMaxOn (fun p : A → ℝ ↦
        (∑ a : A, p a * regOptQValue P r hh hτ hγ₀ hγ₁ (s, a)) - τ * (h p).toReal)
      {p : A → ℝ | IsProbDist p} ((regOptPolicy P r hh hτ hγ₀ hγ₁ s).toProbDist) := by
  have hspec := (exists_isMaxOn_regActionObj hh hτ
    (fun a ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a)).choose_spec
  rw [regOptPolicy_def]
  simp_rw [regOptQValue_eq_bellmanActionVal P r hh hτ hγ₀ hγ₁ (s, _),
    IsProbDist.toProbDist_toPMF hspec.1]
  exact hspec.2

theorem regBellmanOp_regOptPolicy [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regBellmanOp P r h τ γ (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptValue P r hh hτ hγ₀ hγ₁) =
      regOptValue P r hh hτ hγ₀ hγ₁ := by
  ext s
  let pStar := (exists_isMaxOn_regActionObj hh hτ
    (fun a ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a)).choose
  have hspec := (exists_isMaxOn_regActionObj hh hτ
    (fun a ↦ bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a)).choose_spec
  have heq : (regOptPolicy P r hh hτ hγ₀ hγ₁ s).toProbDist = pStar := by
    rw [regOptPolicy_def]; exact IsProbDist.toProbDist_toPMF hspec.1
  rw [regBellmanOp_apply, regPolicyVal_apply]
  calc (∑ a : A, (regOptPolicy P r hh hτ hγ₀ hγ₁ s a).toReal *
          bellmanActionVal P r γ (regOptValue P r hh hτ hγ₀ hγ₁) s a) -
          τ * (h (regOptPolicy P r hh hτ hγ₀ hγ₁ s).toProbDist).toReal
      = regOptBellmanOp P r h τ γ (regOptValue P r hh hτ hγ₀ hγ₁) s := by
          simp_rw [← PMF.toProbDist_apply]
          rw [heq, regOptBellmanOp_apply, csSup_regActionObj_eq_of_isMaxOn hspec.1 hspec.2]
    _ = regOptValue P r hh hτ hγ₀ hγ₁ s :=
        congr_fun (regOptBellmanOp_regOptValue P r hh hτ hγ₀ hγ₁) s

@[simp] theorem regPolicyValue_regOptPolicy [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regPolicyValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) =
      regOptValue P r hh hτ hγ₀ hγ₁ :=
  (regPolicyValue_unique P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁)
    (regBellmanOp_regOptPolicy P r hh hτ hγ₀ hγ₁)).symm

@[simp] theorem regPolicyQValue_regOptPolicy [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    regPolicyQValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) =
      regOptQValue P r hh hτ hγ₀ hγ₁ := by
  ext sa; rw [regPolicyQValue_eq_bellmanActionVal, regPolicyValue_regOptPolicy,
    regOptQValue_eq_bellmanActionVal]

theorem regPolicyValue_le_regOptValue [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    regPolicyValue P r h τ hγ₀ hγ₁ π ≤ regOptValue P r hh hτ hγ₀ hγ₁ :=
  regPolicyValue_le_of_regBellmanOp_le P r h τ hγ₀ hγ₁ π
    ((regBellmanOp_le_regOptBellmanOp P r hh hτ γ π _).trans_eq
      (regOptBellmanOp_regOptValue P r hh hτ hγ₀ hγ₁))

theorem regPolicyQValue_le_regOptQValue [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    regPolicyQValue P r h τ hγ₀ hγ₁ π ≤ regOptQValue P r hh hτ hγ₀ hγ₁ := fun sa ↦ by
  rw [regPolicyQValue_eq_bellmanActionVal, regOptQValue_eq_bellmanActionVal]
  exact bellmanActionVal_mono P r hγ₀ (regPolicyValue_le_regOptValue P r hh hτ hγ₀ hγ₁ π) sa.1 sa.2

end RegOptBellman

/-! ### 4. Discounted Visitation, Performance Difference, Bounds, and Three-Point Descent -/

section VisitationAndPDL
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Discounted state-visitation measure $d_\mu^\pi(s) := (1 - \gamma)\,\rho_{\mu,\pi}(s)$. -/
def discountedVisitation (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) : S → ℝ :=
  (1 - γ) • ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μ.toProbDist π

lemma discountedVisitation_def (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) :
    discountedVisitation P hγ₀ hγ₁ μ π =
      (1 - γ) • ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μ.toProbDist π := by
  unfold discountedVisitation; rfl

@[simp, grind =] lemma discountedVisitation_apply (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : PMF S) (π : S → PMF A) (s : S) :
    discountedVisitation P hγ₀ hγ₁ μ π s =
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s := by
  unfold discountedVisitation; rfl

lemma discountedVisitation_nonneg (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) (s : S) : 0 ≤ discountedVisitation P hγ₀ hγ₁ μ π s :=
  mul_nonneg (sub_nonneg.mpr hγ₁.le) (stateOccupancy_nonneg P hγ₀ hγ₁ μ.toProbDist_nonneg π s)

theorem discountedVisitation_flow_eq (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) (s' : S) :
    discountedVisitation P hγ₀ hγ₁ μ π s' -
      γ * ∑ s : S, ∑ a : A, discountedVisitation P hγ₀ hγ₁ μ π s * (π s a).toReal *
        (P s a s').toReal = (1 - γ) * (μ s').toReal := by
  calc discountedVisitation P hγ₀ hγ₁ μ π s' -
          γ * ∑ s : S, ∑ a : A, discountedVisitation P hγ₀ hγ₁ μ π s * (π s a).toReal *
            (P s a s').toReal
      = (1 - γ) * (stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s' -
          γ * ∑ s : S, ∑ a : A, stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s *
            (π s a).toReal * (P s a s').toReal) := by
        simp only [discountedVisitation_apply, mul_sub, Finset.mul_sum]
        congr 1; exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring
    _ = (1 - γ) * (μ s').toReal := by
        rw [stateOccupancy_flow_eq P hγ₀ hγ₁ μ.toProbDist π s', PMF.toProbDist_apply]

theorem discountedVisitation_sum_eq_one (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) : ∑ s : S, discountedVisitation P hγ₀ hγ₁ μ π s = 1 := by
  have hflow := (isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
    μ.toProbDist_nonneg π).one_sub_mul_sum_eq
  simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
    μ.isProbDist_toProbDist.sum_eq_one] at hflow
  simp only [discountedVisitation_apply, ← Finset.mul_sum, hflow]

theorem isProbDist_discountedVisitation (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) : IsProbDist (discountedVisitation P hγ₀ hγ₁ μ π) :=
  isProbDist_iff.mpr ⟨discountedVisitation_nonneg P hγ₀ hγ₁ μ π,
    discountedVisitation_sum_eq_one P hγ₀ hγ₁ μ π⟩

theorem discountedVisitation_ge_one_sub_mul (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : PMF S) (π : S → PMF A) (s : S) :
    (1 - γ) * (μ s).toReal ≤ discountedVisitation P hγ₀ hγ₁ μ π s := by
  have hnonneg : 0 ≤ γ * ∑ s₀ : S, ∑ a : A, discountedVisitation P hγ₀ hγ₁ μ π s₀ *
      (π s₀ a).toReal * (P s₀ a s).toReal :=
    mul_nonneg hγ₀ (sum_nonneg fun s₀ _ ↦ sum_nonneg fun a _ ↦ mul_nonneg
      (mul_nonneg (discountedVisitation_nonneg P hγ₀ hγ₁ μ π s₀) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
  linarith [discountedVisitation_flow_eq P hγ₀ hγ₁ μ π s]

theorem discountedVisitation_stationary_eq (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {ν : PMF S} (π : S → PMF A)
    (hν : IsStationaryMeasure (stateTransitionMatrix P π) ν.toProbDist) :
    discountedVisitation P hγ₀ hγ₁ ν π = ν.toProbDist := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hstat := (isStationaryMeasure_iff _ _).mp hν
  have hocc : occupancyAdjointOp P γ ν.toProbDist π ((1 - γ)⁻¹ • ν.toProbDist) =
      (1 - γ)⁻¹ • ν.toProbDist := by
    ext s'
    have hs' := congr_fun hstat s'; rw [vecMul_stateTransitionMatrix] at hs'
    simp only [occupancyAdjointOp_apply, Pi.smul_apply, smul_eq_mul, PMF.toProbDist_apply] at hs' ⊢
    have hsum : ∑ s : S, ∑ a : A, (1 - γ)⁻¹ * (ν s).toReal * (π s a).toReal * (P s a s').toReal =
        (1 - γ)⁻¹ * ∑ s : S, (ν s).toReal * ∑ a : A, (π s a).toReal * (P s a s').toReal := by
      simp only [Finset.mul_sum]; exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring
    rw [hsum, hs']; field_simp; ring
  have hso := (stateOccupancy_unique P hγ₀ hγ₁ ν.toProbDist π hocc).symm
  ext s
  rw [discountedVisitation_apply, hso, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

theorem discountedVisitation_eq_tsum [DecidableEq S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) (π : S → PMF A) (s : S) :
    discountedVisitation P hγ₀ hγ₁ μ π s = (1 - γ) * ∑' t : ℕ, γ ^ t *
      (μ.toProbDist ᵥ* stateTransitionMatrix P π ^ t) s := by
  let M : Matrix S S ℝ := stateTransitionMatrix P π
  have hprob := isProbDist_vecMul_pow_stateTransitionMatrix P π μ.isProbDist_toProbDist
  have hsum (s' : S) : Summable (fun t : ℕ ↦ γ ^ t * (μ.toProbDist ᵥ* M ^ t) s') := by
    refine (summable_geometric_of_lt_one hγ₀ hγ₁).of_norm_bounded fun t ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ₀ t), Real.norm_eq_abs,
      abs_of_nonneg ((hprob t).nonneg s')]
    exact mul_le_of_le_one_right (pow_nonneg hγ₀ t) ((hprob t).le_one s')
  let ρ : S → ℝ := fun s' ↦ ∑' t : ℕ, γ ^ t * (μ.toProbDist ᵥ* M ^ t) s'
  suffices hfix : occupancyAdjointOp P γ μ.toProbDist π ρ = ρ by
    rw [discountedVisitation_apply, (stateOccupancy_unique P hγ₀ hγ₁ μ.toProbDist π hfix).symm]
  ext s'
  have hmat : ∑ u : S, ∑ a : A, ρ u * (π u a).toReal * (P u a s').toReal = (ρ ᵥ* M) s' := by
    rw [vecMul_stateTransitionMatrix]
    exact sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hstep : (ρ ᵥ* M) s' = ∑' t : ℕ, γ ^ t * (μ.toProbDist ᵥ* M ^ (t + 1)) s' := by
    have h1 : (ρ ᵥ* M) s' = ∑ u : S, ∑' t : ℕ, (γ ^ t * (μ.toProbDist ᵥ* M ^ t) u) * M u s' :=
      sum_congr rfl fun u _ ↦ (tsum_mul_right).symm
    rw [h1, ← Summable.tsum_finsetSum fun u _ ↦ (hsum u).mul_right (M u s')]
    refine tsum_congr fun t ↦ ?_
    calc ∑ u : S, (γ ^ t * (μ.toProbDist ᵥ* M ^ t) u) * M u s'
        = γ ^ t * ((μ.toProbDist ᵥ* M ^ t) ᵥ* M) s' := by
          rw [Matrix.vecMul, dotProduct, Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = γ ^ t * (μ.toProbDist ᵥ* M ^ (t + 1)) s' := by rw [Matrix.vecMul_vecMul, pow_succ]
  rw [occupancyAdjointOp_apply, hmat, hstep, ← tsum_mul_left]
  symm; dsimp only [ρ]
  rw [(hsum s').tsum_eq_zero_add, pow_zero, pow_zero, one_mul, Matrix.vecMul_one]
  exact congrArg ((μ.toProbDist s') + ·) (tsum_congr fun t ↦ by rw [pow_succ']; ring)

/-- **Performance difference lemma (Bellman residual form, )**:
$V_\tau^\pi(\mu) - V_\tau^{\pi'}(\mu) = (1 - \gamma)^{-1} \sum_s d_\mu^\pi(s)\,
(\mathcal{T}_\tau^\pi V_\tau^{\pi'}(s) - V_\tau^{\pi'}(s))$. -/
theorem performance_difference_eq_bellman (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π π' : S → PMF A) (μ : PMF S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ π μ - regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ =
      (1 - γ)⁻¹ * ∑ s : S, discountedVisitation P hγ₀ hγ₁ μ π s *
        (regBellmanOp P r h τ γ π (regPolicyValue P r h τ hγ₀ hγ₁ π') s -
          regPolicyValue P r h τ hγ₀ hγ₁ π' s) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  let V' := regPolicyValue P r h τ hγ₀ hγ₁ π'
  let d := discountedVisitation P hγ₀ hγ₁ μ π
  have hV_occ : (1 - γ) * regPolicyDistValue P r h τ hγ₀ hγ₁ π μ =
      ∑ s : S, d s * ((∑ a : A, (π s a).toReal * r s a) - τ * regPolicyVal h π s) := by
    have hocc := sum_policyOccupancyFlow_mul_reward P (regReward r h τ π) hγ₀ hγ₁ μ.toProbDist π
    simp only [PMF.toProbDist_apply, policyOccupancyFlow_apply] at hocc
    rw [regPolicyDistValue_apply]; simp_rw [regPolicyValue_def]
    rw [← hocc, Finset.mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have hsplit : ∑ a : A, stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s * (π s a).toReal *
        regReward r h τ π s a = stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s *
          ((∑ a : A, (π s a).toReal * r s a) - τ * regPolicyVal h π s) := by
      simp_rw [regReward_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
      · exact sum_congr rfl fun a _ ↦ by ring
      · rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    rw [hsplit]; simp only [d, discountedVisitation_apply]; ring
  have hV'_flow : (1 - γ) * regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ =
      ∑ s : S, d s * (V' s - γ * ∑ a : A, (π s a).toReal *
        ∑ s' : S, (P s a s').toReal * V' s') := by
    have hswap : ∑ s' : S, (γ * ∑ s : S, ∑ a : A, d s * (π s a).toReal * (P s a s').toReal) *
        V' s' = ∑ s : S, d s * (γ * ∑ a : A, (π s a).toReal *
          ∑ s' : S, (P s a s').toReal * V' s') := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun s' _ ↦ by ring
    rw [regPolicyDistValue_apply, Finset.mul_sum]
    calc ∑ s' : S, (1 - γ) * ((μ s').toReal * V' s')
        = ∑ s' : S, (d s' - γ * ∑ s : S, ∑ a : A, d s * (π s a).toReal *
            (P s a s').toReal) * V' s' :=
          sum_congr rfl fun s' _ ↦ by rw [discountedVisitation_flow_eq]; ring
      _ = (∑ s' : S, d s' * V' s') - ∑ s' : S, (γ * ∑ s : S, ∑ a : A, d s * (π s a).toReal *
            (P s a s').toReal) * V' s' := by simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = ∑ s : S, d s * (V' s - γ * ∑ a : A, (π s a).toReal *
            ∑ s' : S, (P s a s').toReal * V' s') := by
          rw [hswap, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun s _ ↦ by ring
  have hdiff : (1 - γ) * (regPolicyDistValue P r h τ hγ₀ hγ₁ π μ -
      regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ) =
      ∑ s : S, d s * (regBellmanOp P r h τ γ π V' s - V' s) := by
    rw [mul_sub, hV_occ, hV'_flow, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [regBellmanOp_apply, bellmanActionVal_def, mul_add, Finset.sum_add_distrib]
    have hpull : ∑ a : A, (π s a).toReal * (γ * ∑ s' : S, (P s a s').toReal * V' s') =
        γ * ∑ a : A, (π s a).toReal * ∑ s' : S, (P s a s').toReal * V' s' := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun a _ ↦ by ring
    rw [hpull]; ring
  calc regPolicyDistValue P r h τ hγ₀ hγ₁ π μ - regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ
      = (1 - γ)⁻¹ * ((1 - γ) * (regPolicyDistValue P r h τ hγ₀ hγ₁ π μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (1 - γ)⁻¹ * ∑ s : S, d s * (regBellmanOp P r h τ γ π V' s - V' s) := by rw [hdiff]

/-- **Performance difference lemma (action-value advantage form, )**:
$V_\tau^\pi(\mu) - V_\tau^{\pi'}(\mu) = (1 - \gamma)^{-1} \sum_s d_\mu^\pi(s)\,
(\langle \pi(\cdot \mid s) - \pi'(\cdot \mid s), Q_\tau^{\pi'}(s, \cdot)\rangle -
\tau(h^\pi(s) - h^{\pi'}(s)))$. -/
theorem performance_difference_eq_q (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π π' : S → PMF A) (μ : PMF S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ π μ - regPolicyDistValue P r h τ hγ₀ hγ₁ π' μ =
      (1 - γ)⁻¹ * ∑ s : S, discountedVisitation P hγ₀ hγ₁ μ π s *
        ((∑ a : A, ((π s a).toReal - (π' s a).toReal) *
            regPolicyQValue P r h τ hγ₀ hγ₁ π' (s, a)) -
          τ * (regPolicyVal h π s - regPolicyVal h π' s)) := by
  rw [performance_difference_eq_bellman]
  congr 1; refine sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
  rw [regBellmanOp_apply]
  simp_rw [← regPolicyQValue_eq_bellmanActionVal P r h τ hγ₀ hγ₁ π' (s, _)]
  rw [regPolicyValue_eq_sum_regPolicyQValue P r h τ hγ₀ hγ₁ π' s]
  simp_rw [sub_mul, Finset.sum_sub_distrib]; ring

/-- **Uniform value bound**:
$|V_\tau^\pi(s)| \le \frac{1 + \tau H_h}{1 - \gamma}$. -/
theorem abs_regPolicyValue_le {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
    (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    |regPolicyValue P r h τ hγ₀ hγ₁ π s| ≤ (1 + τ * simplexMirrorBound h) / (1 - γ) := by
  have : Nonempty A := (π s).isProbDist_toProbDist.nonempty
  let M : ℝ := (1 + τ * simplexMirrorBound h) / (1 - γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hM_eq : 1 + τ * simplexMirrorBound h + γ * M = M := by
    dsimp only [M]; field_simp [h1γ.ne']; ring
  have hbd (s' : S) : |(h (π s').toProbDist).toReal| ≤ simplexMirrorBound h :=
    hh.abs_toReal_le_mirrorBound (π s').isProbDist_toProbDist
  have hconst (c : ℝ) (s' : S) (a : A) :
      bellmanActionVal P r γ (Function.const S c) s' a = r s' a + γ * c := by
    simp [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one]
  have hsup : regBellmanOp P r h τ γ π (Function.const S M) ≤ Function.const S M := fun s' ↦ by
    rw [regBellmanOp_apply, regPolicyVal_apply, Function.const_apply]
    have hsum_le : ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S M) s' a ≤
        1 + γ * M := by
      calc ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S M) s' a
          ≤ ∑ a : A, (π s' a).toReal * (1 + γ * M) := sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (by rw [hconst]; linarith [hr.le_one s' a])
              ENNReal.toReal_nonneg
        _ = 1 + γ * M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    nlinarith [(abs_le.mp (hbd s')).1]
  have hsub : Function.const S (-M) ≤ regBellmanOp P r h τ γ π (Function.const S (-M)) :=
    fun s' ↦ by
      rw [regBellmanOp_apply, regPolicyVal_apply, Function.const_apply]
      have hsum_ge : γ * (-M) ≤
          ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S (-M)) s' a := by
        calc γ * (-M) = ∑ a : A, (π s' a).toReal * (γ * (-M)) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          _ ≤ ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S (-M)) s' a :=
              sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                (by rw [hconst]; linarith [hr.nonneg s' a]) ENNReal.toReal_nonneg
      nlinarith [(abs_le.mp (hbd s')).2]
  exact abs_le.mpr ⟨le_regPolicyValue_of_le_regBellmanOp P r h τ hγ₀ hγ₁ π hsub s,
    regPolicyValue_le_of_regBellmanOp_le P r h τ hγ₀ hγ₁ π hsup s⟩

/-- **Uniform action-value bound**:
$|Q_\tau^\pi(s, a)| \le \frac{1 + \tau\gamma H_h}{1 - \gamma}$. -/
theorem abs_regPolicyQValue_le {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
    (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    |regPolicyQValue P r h τ hγ₀ hγ₁ π sa| ≤ (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsum_abs : |∑ s' : S, (P sa.1 sa.2 s').toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s'| ≤
      (1 + τ * simplexMirrorBound h) / (1 - γ) := by
    calc |∑ s' : S, (P sa.1 sa.2 s').toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s'|
        ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal * regPolicyValue P r h τ hγ₀ hγ₁ π s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * ((1 + τ * simplexMirrorBound h) / (1 - γ)) :=
          sum_le_sum fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (abs_regPolicyValue_le hr hh hτ hγ₀ hγ₁ π s')
              ENNReal.toReal_nonneg
      _ = (1 + τ * simplexMirrorBound h) / (1 - γ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [regPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def]
  have hbd := abs_le.mp hsum_abs
  have hup_id : 1 + γ * ((1 + τ * simplexMirrorBound h) / (1 - γ)) =
      (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by field_simp [h1γ.ne']; ring
  have hlo_id : -(1 + τ * γ * simplexMirrorBound h) / (1 - γ) ≤
      -(γ * ((1 + τ * simplexMirrorBound h) / (1 - γ))) := by
    rw [neg_div, neg_le_neg_iff, mul_div_assoc', div_le_div_iff_of_pos_right h1γ]
    nlinarith [hh.mirrorBound_nonneg]
  exact abs_le.mpr ⟨by linarith [hr.nonneg sa.1 sa.2, mul_le_mul_of_nonneg_left hbd.1 hγ₀],
    by linarith [hr.le_one sa.1 sa.2, mul_le_mul_of_nonneg_left hbd.2 hγ₀]⟩

theorem abs_regOptValue_le [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hr : IsNormalizedReward r) (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    |regOptValue P r hh hτ hγ₀ hγ₁ s| ≤ (1 + τ * simplexMirrorBound h) / (1 - γ) := by
  rw [← regPolicyValue_regOptPolicy P r hh hτ hγ₀ hγ₁]
  exact abs_regPolicyValue_le hr hh hτ hγ₀ hγ₁ _ s

theorem abs_regOptQValue_le [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hr : IsNormalizedReward r) (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    |regOptQValue P r hh hτ hγ₀ hγ₁ sa| ≤ (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
  rw [← regPolicyQValue_regOptPolicy P r hh hτ hγ₀ hγ₁]
  exact abs_regPolicyQValue_le hr hh hτ hγ₀ hγ₁ _ sa

end VisitationAndPDL

section BregmanAndPMD
variable {S A : Type*} [Fintype A]

/-- Statewise Bregman divergence
$D_{\pi_{\mathrm{Base}}}^{\pi_{\mathrm{Target}}}(s) :=
D_h(\pi_{\mathrm{Target}}(\cdot \mid s) \,\|\, \pi_{\mathrm{Base}}(\cdot \mid s))$. -/
def bregmanStateDiv (h : (A → ℝ) → EReal) (πBase πTarget : S → PMF A) (s : S) : ℝ :=
  bregmanDivergence (fun z ↦ (h z).toReal) (πTarget s).toProbDist (πBase s).toProbDist

lemma bregmanStateDiv_def (h : (A → ℝ) → EReal) (πBase πTarget : S → PMF A) (s : S) :
    bregmanStateDiv h πBase πTarget s =
      bregmanDivergence (fun z ↦ (h z).toReal) (πTarget s).toProbDist (πBase s).toProbDist := by
  unfold bregmanStateDiv; rfl

@[simp, grind =] lemma bregmanStateDiv_apply (h : (A → ℝ) → EReal)
    (πBase πTarget : S → PMF A) (s : S) : bregmanStateDiv h πBase πTarget s =
      bregmanDivergence (fun z ↦ (h z).toReal) (πTarget s).toProbDist (πBase s).toProbDist := by
  unfold bregmanStateDiv; rfl

lemma bregmanStateDiv_self (h : (A → ℝ) → EReal) (π : S → PMF A) (s : S) :
    bregmanStateDiv h π π s = 0 := by simp

lemma bregmanStateDiv_nonneg {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {πBase : S → PMF A} (hBase : IsPolicyInteriorDom h πBase) (πTarget : S → PMF A) (s : S) :
    0 ≤ bregmanStateDiv h πBase πTarget s :=
  hh.bregmanDivergence_nonneg (hh.mem_effDom_of_isProbDist (πTarget s).isProbDist_toProbDist)
    (hBase s)

/-- Distribution-averaged Bregman divergence $D_{\pi_{\mathrm{Base}}}^{\pi_{\mathrm{Target}}}(\mu)$.
-/
def bregmanDistDiv [Fintype S] (h : (A → ℝ) → EReal) (πBase πTarget : S → PMF A)
    (μ : PMF S) : ℝ := ∑ s : S, (μ s).toReal * bregmanStateDiv h πBase πTarget s

lemma bregmanDistDiv_def [Fintype S] (h : (A → ℝ) → EReal) (πBase πTarget : S → PMF A)
    (μ : PMF S) : bregmanDistDiv h πBase πTarget μ =
      ∑ s : S, (μ s).toReal * bregmanStateDiv h πBase πTarget s := by unfold bregmanDistDiv; rfl

@[simp, grind =] lemma bregmanDistDiv_apply [Fintype S] (h : (A → ℝ) → EReal)
    (πBase πTarget : S → PMF A) (μ : PMF S) : bregmanDistDiv h πBase πTarget μ =
      ∑ s : S, (μ s).toReal * bregmanStateDiv h πBase πTarget s := by unfold bregmanDistDiv; rfl

lemma bregmanDistDiv_self [Fintype S] (h : (A → ℝ) → EReal)
    (π : S → PMF A) (μ : PMF S) : bregmanDistDiv h π π μ = 0 := by simp

lemma bregmanDistDiv_nonneg [Fintype S] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {πBase : S → PMF A} (hBase : IsPolicyInteriorDom h πBase) (πTarget : S → PMF A)
    (μ : PMF S) : 0 ≤ bregmanDistDiv h πBase πTarget μ :=
  sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (bregmanStateDiv_nonneg hh hBase πTarget s)

/-- Statewise PMD update predicate. -/
def IsPMDStep (h : (A → ℝ) → EReal) (Q : S × A → ℝ) (τ η : ℝ)
    (πCur πNext : S → PMF A) (s : S) : Prop :=
  IsSimplexMirrorStep h (fun a ↦ Q (s, a)) τ η (πCur s).toProbDist (πNext s).toProbDist

lemma isPMDStep_def (h : (A → ℝ) → EReal) (Q : S × A → ℝ) (τ η : ℝ)
    (πCur πNext : S → PMF A) (s : S) : IsPMDStep h Q τ η πCur πNext s =
      IsSimplexMirrorStep h (fun a ↦ Q (s, a)) τ η (πCur s).toProbDist (πNext s).toProbDist := by
  unfold IsPMDStep; rfl

@[simp, grind =] lemma isPMDStep_iff {h : (A → ℝ) → EReal} {Q : S × A → ℝ} {τ η : ℝ}
    {πCur πNext : S → PMF A} {s : S} : IsPMDStep h Q τ η πCur πNext s ↔
      IsSimplexMirrorStep h (fun a ↦ Q (s, a)) τ η (πCur s).toProbDist (πNext s).toProbDist := by
  unfold IsPMDStep; rfl

theorem isPMDStep_iff_isMaxOn {h : (A → ℝ) → EReal} {Q : S × A → ℝ} {τ η : ℝ}
    {πCur πNext : S → PMF A} {s : S} :
    IsPMDStep h Q τ η πCur πNext s ↔
      IsMaxOn (fun p ↦ (∑ a : A, p a * Q (s, a)) - τ * (h p).toReal -
          η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p (πCur s).toProbDist)
        {p : A → ℝ | IsProbDist p} (πNext s).toProbDist := by
  rw [isPMDStep_iff, isSimplexMirrorStep_iff_isMaxOn]
  exact and_iff_right (πNext s).isProbDist_toProbDist

/-- Canonical PMD successor policy selecting a statewise maximizer. -/
def pmdNextPolicy [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (Q : S × A → ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) (πCur : S → PMF A) : S → PMF A :=
  fun s ↦ (isSimplexMirrorStep_iff.mp
    (hh.exists_isSimplexMirrorStep (fun a ↦ Q (s, a)) hτ hη
      (πCur s).toProbDist).choose_spec).1.toPMF

lemma pmdNextPolicy_def [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (Q : S × A → ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) (πCur : S → PMF A) :
    pmdNextPolicy hh Q hτ hη πCur = fun s ↦ (isSimplexMirrorStep_iff.mp
      (hh.exists_isSimplexMirrorStep (fun a ↦ Q (s, a)) hτ hη
        (πCur s).toProbDist).choose_spec).1.toPMF := by unfold pmdNextPolicy; rfl

theorem isPMDStep_pmdNextPolicy [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (Q : S × A → ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) (πCur : S → PMF A) (s : S) :
    IsPMDStep h Q τ η πCur (pmdNextPolicy hh Q hτ hη πCur) s := by
  have hspec := (hh.exists_isSimplexMirrorStep (fun a ↦ Q (s, a)) hτ hη
    (πCur s).toProbDist).choose_spec
  rw [isPMDStep_iff, pmdNextPolicy_def, IsProbDist.toProbDist_toPMF]; exact hspec

theorem IsPMDStep.mem_interior_effDom [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {Q : S × A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) {πCur πNext : S → PMF A} {s : S}
    (hCur : (πCur s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤})
    (hstep : IsPMDStep h Q τ η πCur πNext s) :
    (πNext s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤} :=
  IsSimplexMirror.IsSimplexMirrorStep.mem_interior_effDom hh hτ hη
    (πCur s).isProbDist_toProbDist hCur hstep

theorem IsPMDStep.isPolicyInteriorDom [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {Q : S × A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) {πCur πNext : S → PMF A}
    (hCur : IsPolicyInteriorDom h πCur) (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s) :
    IsPolicyInteriorDom h πNext :=
  fun s ↦ (hstep s).mem_interior_effDom hh hτ hη (hCur s)

/-- **Three-point inequality** for $0 \le \tau$, $0 < \eta$,
and comparator $p \in \Delta(A)$. -/
theorem IsPMDStep.three_point_le [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {Q : S × A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) {πCur πNext : S → PMF A} {s : S}
    (hCur : (πCur s).toProbDist ∈ interior {z : A → ℝ | h z ≠ ⊤})
    (hstep : IsPMDStep h Q τ η πCur πNext s) {p : A → ℝ} (hp : IsProbDist p) :
    η⁻¹ * (bregmanStateDiv h πCur πNext s +
        (1 + η * τ) * bregmanDivergence (fun z ↦ (h z).toReal) p (πNext s).toProbDist -
        bregmanDivergence (fun z ↦ (h z).toReal) p (πCur s).toProbDist) ≤
      (∑ a : A, ((πNext s a).toReal - p a) * Q (s, a)) -
        τ * (regPolicyVal h πNext s - (h p).toReal) := by
  simpa only [bregmanStateDiv_apply, regPolicyVal_apply, PMF.toProbDist_apply] using
    IsSimplexMirror.IsSimplexMirrorStep.three_point_le hh hτ hη
      (πCur s).isProbDist_toProbDist hCur hstep hp

theorem IsPMDStep.three_point_policy_le [Nonempty A] {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {Q : S × A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η)
    {πCur πNext : S → PMF A} {s : S} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : IsPMDStep h Q τ η πCur πNext s) (πRef : S → PMF A) :
    η⁻¹ * (bregmanStateDiv h πCur πNext s +
        (1 + η * τ) * bregmanStateDiv h πNext πRef s -
        bregmanStateDiv h πCur πRef s) ≤
      (∑ a : A, ((πNext s a).toReal - (πRef s a).toReal) * Q (s, a)) -
        τ * (regPolicyVal h πNext s - regPolicyVal h πRef s) := by
  simpa only [bregmanStateDiv_apply, regPolicyVal_apply, PMF.toProbDist_apply] using
    hstep.three_point_le hh hτ hη (hCur s) (πRef s).isProbDist_toProbDist

theorem bregmanStateDiv_ge_of_isSimplexStrongConvex {h : (A → ℝ) → EReal} {lam : ℝ}
    (hsc : IsSimplexStrongConvex h lam) (hh : IsSimplexMirror h) {πBase : S → PMF A}
    (hBase : IsPolicyInteriorDom h πBase) (πTarget : S → PMF A) (s : S) :
    lam / 2 * l1VecNorm ((πTarget s).toProbDist - (πBase s).toProbDist) ^ 2 ≤
      bregmanStateDiv h πBase πTarget s :=
  hsc.bregmanDivergence_ge hh (πTarget s).isProbDist_toProbDist (πBase s).isProbDist_toProbDist
    (hBase s)

theorem bregmanDistDiv_ge_of_isSimplexStrongConvex [Fintype S] {h : (A → ℝ) → EReal} {lam : ℝ}
    (hsc : IsSimplexStrongConvex h lam) (hh : IsSimplexMirror h) {πBase : S → PMF A}
    (hBase : IsPolicyInteriorDom h πBase) (πTarget : S → PMF A) (μ : PMF S) :
    lam / 2 * ∑ s : S, (μ s).toReal *
        l1VecNorm ((πTarget s).toProbDist - (πBase s).toProbDist) ^ 2 ≤
      bregmanDistDiv h πBase πTarget μ := by
  rw [bregmanDistDiv_apply, Finset.mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  calc lam / 2 * ((μ s).toReal * l1VecNorm ((πTarget s).toProbDist - (πBase s).toProbDist) ^ 2)
      = (μ s).toReal * (lam / 2 *
          l1VecNorm ((πTarget s).toProbDist - (πBase s).toProbDist) ^ 2) := by ring
    _ ≤ (μ s).toReal * bregmanStateDiv h πBase πTarget s :=
        mul_le_mul_of_nonneg_left
          (bregmanStateDiv_ge_of_isSimplexStrongConvex hsc hh hBase πTarget s)
          ENNReal.toReal_nonneg

theorem IsPMDStep.eq_of_isSimplexStrongConvex [Nonempty A] {h : (A → ℝ) → EReal}
    {Q : S × A → ℝ} {τ η : ℝ} {πCur πNext₁ πNext₂ : S → PMF A} {s : S}
    (hstep₁ : IsPMDStep h Q τ η πCur πNext₁ s) (hstep₂ : IsPMDStep h Q τ η πCur πNext₂ s)
    (hh : IsSimplexMirror h) {lam : ℝ} (hsc : IsSimplexStrongConvex h lam)
    (hτ : 0 ≤ τ) (hη : 0 < η) (hCur : IsPolicyInteriorDom h πCur) :
    πNext₁ s = πNext₂ s := by
  have hvec : (πNext₁ s).toProbDist = (πNext₂ s).toProbDist :=
    IsSimplexMirrorStep.eq_of_isSimplexStrongConvex hstep₁ hstep₂ hh hsc hτ hη
      (πCur s).isProbDist_toProbDist (hCur s)
  ext a; have ha := congr_fun hvec a; simp only [PMF.toProbDist_apply] at ha
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)).mp ha

end BregmanAndPMD

end Papers.arxiv_2609_39837

end
end
