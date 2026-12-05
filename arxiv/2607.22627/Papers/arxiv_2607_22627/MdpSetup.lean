module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwan Lee, "Spectral Analysis of
   Heavy-Ball Q-value Iteration", arXiv:2607.22627, https://arxiv.org/abs/2607.22627. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted MDP Setup, Bellman Difference Selectors, and Orthogonal Complements

Formalizes the finite discounted Markov decision process (MDP) matrix representation,
action-block indexing, Bellman optimality operator `F`, optimal Q-function `Q★`, policy selector
convex-hull and row-stochasticity lemmas (`lem:bellman_difference_selector` and
`lem:bellman_difference_fixed_point_selector`), and existence of orthonormal complement bases on
Euclidean spaces (`arXiv:2607.22627`, Section 3.3 and Appendix A.2) under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_22627

open scoped BigOperators Matrix ENNReal NNReal

/-! ### Action-Block Index Equivalence -/

section ActionBlockIndex

variable (S A : Type*) [Fintype S] [Fintype A]

/-- Action-block indexing `S × A ≃ Fin (|S| * |A|)` ordering state-action pairs as
`(1,1), (2,1), ..., (|S|,1), (1,2), ..., (|S|,|A|)`. -/
def actionBlockEquiv : S × A ≃ Fin (Fintype.card S * Fintype.card A) :=
  (Equiv.prodComm S A).trans
    ((Equiv.prodCongr (Fintype.equivFin A) (Fintype.equivFin S)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm (Fintype.card A) (Fintype.card S)))))

/-- Definitional unfolding of `actionBlockEquiv`. -/
lemma actionBlockEquiv_def :
    actionBlockEquiv S A = (Equiv.prodComm S A).trans
      ((Equiv.prodCongr (Fintype.equivFin A) (Fintype.equivFin S)).trans
        (finProdFinEquiv.trans
          (finCongr (Nat.mul_comm (Fintype.card A) (Fintype.card S))))) := (rfl)

variable {S A}

/-- Evaluation formula for `actionBlockEquiv` on `(s, a)`. -/
@[simp] lemma actionBlockEquiv_apply (sa : S × A) :
    actionBlockEquiv S A sa = finCongr (Nat.mul_comm (Fintype.card A) (Fintype.card S))
      (finProdFinEquiv (Fintype.equivFin A sa.2, Fintype.equivFin S sa.1)) := (rfl)

/-- Inverse evaluation formula for `actionBlockEquiv`. -/
@[simp] lemma actionBlockEquiv_symm_apply (k : Fin (Fintype.card S * Fintype.card A)) :
    (actionBlockEquiv S A).symm k =
      ((Fintype.equivFin S).symm
        (finProdFinEquiv.symm
          (finCongr (Nat.mul_comm (Fintype.card A) (Fintype.card S)).symm k)).2,
       (Fintype.equivFin A).symm
        (finProdFinEquiv.symm
          (finCongr (Nat.mul_comm (Fintype.card A) (Fintype.card S)).symm k)).1) := (rfl)

/-- Natural-number index formula confirming action-block ordering `(s, a) ↦ a * |S| + s`. -/
theorem val_actionBlockEquiv (s : S) (a : A) :
    (actionBlockEquiv S A (s, a) : ℕ) =
      (Fintype.equivFin A a : ℕ) * Fintype.card S + (Fintype.equivFin S s : ℕ) := by
  simp [actionBlockEquiv_apply]; ring

end ActionBlockIndex

/-! ### MDP Matrix Representation and Bellman Optimality Operator -/

section MdpMatrices

variable {S A : Type*}

/-- Expected one-step reward vector `R(s, a) = ∑ s', P(s' | s, a) * r(s, a, s')`. -/
def expectedReward [Fintype S] (P : S → A → PMF S) (r : S → A → S → ℝ) (sa : S × A) : ℝ :=
  ∑ s' : S, (P sa.1 sa.2 s').toReal * r sa.1 sa.2 s'

/-- Definitional unfolding of `expectedReward`. -/
lemma expectedReward_def [Fintype S] (P : S → A → PMF S) (r : S → A → S → ℝ) :
    expectedReward P r = fun sa ↦ ∑ s' : S, (P sa.1 sa.2 s').toReal * r sa.1 sa.2 s' := (rfl)

/-- Pointwise evaluation formula for `expectedReward`. -/
@[simp] lemma expectedReward_apply [Fintype S] (P : S → A → PMF S) (r : S → A → S → ℝ)
    (sa : S × A) :
    expectedReward P r sa = ∑ s' : S, (P sa.1 sa.2 s').toReal * r sa.1 sa.2 s' := (rfl)

/-- State-action to next-state transition matrix `P ∈ ℝ^{(S × A) × S}`. -/
def stateTransitionMat (P : S → A → PMF S) : Matrix (S × A) S ℝ :=
  Matrix.of fun sa s' ↦ (P sa.1 sa.2 s').toReal

/-- Definitional unfolding of `stateTransitionMat`. -/
lemma stateTransitionMat_def (P : S → A → PMF S) :
    stateTransitionMat P = Matrix.of fun sa s' ↦ (P sa.1 sa.2 s').toReal := (rfl)

/-- Entry formula for `stateTransitionMat`. -/
@[simp] lemma stateTransitionMat_apply (P : S → A → PMF S) (sa : S × A) (s' : S) :
    stateTransitionMat P sa s' = (P sa.1 sa.2 s').toReal := (rfl)

/-- Every entry of `stateTransitionMat P` is nonnegative. -/
theorem stateTransitionMat_nonneg (P : S → A → PMF S) (sa : S × A) (s' : S) :
    0 ≤ stateTransitionMat P sa s' := ENNReal.toReal_nonneg

/-- Each row of `stateTransitionMat P` sums to `1`. -/
theorem stateTransitionMat_row_sum [Fintype S] (P : S → A → PMF S) (sa : S × A) :
    ∑ s' : S, stateTransitionMat P sa s' = 1 := PMF.sum_toReal_eq_one (P sa.1 sa.2)

/-- Multiplying `stateTransitionMat P` by the all-ones vector yields the all-ones vector. -/
theorem stateTransitionMat_mulVec_one [Fintype S] (P : S → A → PMF S) :
    stateTransitionMat P *ᵥ 1 = 1 := by
  ext sa; simp [Matrix.mulVec, dotProduct, PMF.sum_toReal_eq_one]

/-- Stochastic policy selector matrix `Π^μ ∈ ℝ^{S × (S × A)}`. -/
def policySelectorMat [DecidableEq S] (μ : S → PMF A) : Matrix S (S × A) ℝ :=
  Matrix.of fun s sa' ↦ if s = sa'.1 then (μ s sa'.2).toReal else 0

/-- Definitional unfolding of `policySelectorMat`. -/
lemma policySelectorMat_def [DecidableEq S] (μ : S → PMF A) :
    policySelectorMat μ =
      Matrix.of fun s sa' ↦ if s = sa'.1 then (μ s sa'.2).toReal else 0 := (rfl)

/-- Entry formula for `policySelectorMat`. -/
@[simp] lemma policySelectorMat_apply [DecidableEq S] (μ : S → PMF A) (s : S) (sa' : S × A) :
    policySelectorMat μ s sa' = if s = sa'.1 then (μ s sa'.2).toReal else 0 := (rfl)

/-- Every entry of `policySelectorMat μ` is nonnegative. -/
theorem policySelectorMat_nonneg [DecidableEq S] (μ : S → PMF A) (s : S) (sa' : S × A) :
    0 ≤ policySelectorMat μ s sa' := by
  rw [policySelectorMat_apply]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Action of `policySelectorMat μ` on `Q` averages `Q(s, ·)` under `μ(s)`. -/
@[simp] theorem policySelectorMat_mulVec_apply [Fintype S] [Fintype A] [DecidableEq S]
    (μ : S → PMF A) (Q : S × A → ℝ) (s : S) :
    (policySelectorMat μ *ᵥ Q) s = ∑ a : A, (μ s a).toReal * Q (s, a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Multiplying `policySelectorMat μ` by the all-ones vector yields the all-ones vector. -/
theorem policySelectorMat_mulVec_one [Fintype S] [Fintype A] [DecidableEq S] (μ : S → PMF A) :
    policySelectorMat μ *ᵥ 1 = 1 := by ext s; simp [PMF.sum_toReal_eq_one]

/-- Deterministic policy selector matrix `Π^π ∈ ℝ^{S × (S × A)}`. -/
def detPolicySelectorMat [DecidableEq S] (π : S → A) : Matrix S (S × A) ℝ :=
  policySelectorMat (fun s ↦ PMF.pure (π s))

/-- Definitional unfolding of `detPolicySelectorMat`. -/
lemma detPolicySelectorMat_def [DecidableEq S] (π : S → A) :
    detPolicySelectorMat π = policySelectorMat (fun s ↦ PMF.pure (π s)) := (rfl)

/-- Entry formula for `detPolicySelectorMat`. -/
@[simp] theorem detPolicySelectorMat_apply [DecidableEq S] [DecidableEq A]
    (π : S → A) (s : S) (sa' : S × A) :
    detPolicySelectorMat π s sa' = if sa' = (s, π s) then 1 else 0 := by
  rcases sa' with ⟨s', a'⟩
  rw [detPolicySelectorMat_def, policySelectorMat_apply]
  by_cases hs : s = s'
  · subst hs; by_cases ha : a' = π s <;> simp [PMF.pure_apply, ha]
  · have hne : (s', a') ≠ (s, π s) := fun h ↦ hs (congrArg Prod.fst h).symm
    simp [hs, hne]

/-- Multiplying `detPolicySelectorMat π` by `Q` evaluates `Q` along policy `π`. -/
@[simp] theorem detPolicySelectorMat_mulVec [Fintype S] [Fintype A] [DecidableEq S]
    (π : S → A) (Q : S × A → ℝ) : detPolicySelectorMat π *ᵥ Q = fun s ↦ Q (s, π s) := by
  classical
  ext s
  rw [detPolicySelectorMat_def, policySelectorMat_mulVec_apply]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Multiplying `detPolicySelectorMat π` by the all-ones vector yields `1`. -/
theorem detPolicySelectorMat_mulVec_one [Fintype S] [Fintype A] [DecidableEq S] (π : S → A) :
    detPolicySelectorMat π *ᵥ 1 = 1 := by ext s; simp

end MdpMatrices

section ValueAndBellman

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- State value vector `V_Q(s) = max_{a ∈ A} Q(s, a)`. -/
def valueVec (Q : S × A → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a))

/-- Definitional unfolding of `valueVec`. -/
lemma valueVec_def (Q : S × A → ℝ) :
    valueVec Q = fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := (rfl)

/-- Evaluation formula for `valueVec` at state `s`. -/
@[simp] lemma valueVec_apply (Q : S × A → ℝ) (s : S) :
    valueVec Q s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := (rfl)

/-- Every Q-value `Q(s, a)` is bounded above by `valueVec Q s`. -/
theorem le_valueVec (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ valueVec Q s :=
  Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)

/-- Characterization of `valueVec Q ≤ v` as pointwise inequality for all `(s, a)`. -/
theorem valueVec_le_iff (Q : S × A → ℝ) (v : S → ℝ) :
    valueVec Q ≤ v ↔ ∀ s a, Q (s, a) ≤ v s :=
  ⟨fun h s a ↦ (le_valueVec Q s a).trans (h s),
   fun h s ↦ Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h s a⟩

/-- Monotonicity of `valueVec`. -/
theorem valueVec_mono : Monotone (valueVec (S := S) (A := A)) :=
  fun _ _ h s ↦ Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    (h (s, a)).trans (le_valueVec _ s a)

/-- Constant-shift equivariance of `valueVec`. -/
theorem valueVec_add_const (Q : S × A → ℝ) (c : ℝ) :
    valueVec (Q + Function.const (S × A) c) = valueVec Q + Function.const S c := by
  ext s
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    simp only [Pi.add_apply, Function.const_apply]; linarith [le_valueVec Q s a]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))
    rw [Pi.add_apply, Function.const_apply, valueVec_apply, ha]
    exact le_valueVec (Q + Function.const (S × A) c) s a

/-- Supremum-norm nonexpansiveness `‖V_Q - V_{Q'}‖_∞ ≤ ‖Q - Q'‖_∞`. -/
theorem norm_valueVec_sub_le [Fintype S] (Q Q' : S × A → ℝ) :
    ‖valueVec Q - valueVec Q'‖ ≤ ‖Q - Q'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Q - Q'))).mpr fun s ↦ ?_
  have h1 : Q ≤ Q' + Function.const (S × A) ‖Q - Q'‖ := fun sa ↦ by
    have hn : ‖(Q - Q') sa‖ ≤ ‖Q - Q'‖ := norm_le_pi_norm (Q - Q') sa
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (Q sa - Q' sa)]
  have h2 : Q' ≤ Q + Function.const (S × A) ‖Q - Q'‖ := fun sa ↦ by
    have hn : ‖(Q - Q') sa‖ ≤ ‖Q - Q'‖ := norm_le_pi_norm (Q - Q') sa
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (Q' sa - Q sa)]
  have hup := valueVec_mono h1 s
  have hlo := valueVec_mono h2 s
  rw [valueVec_add_const, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Canonical tie-broken greedy policy `π_Q(s) ∈ argmax_{a ∈ A} Q(s, a)`. -/
def greedyPolicyOfQ (Q : S × A → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose

/-- Definitional unfolding of `greedyPolicyOfQ`. -/
lemma greedyPolicyOfQ_def (Q : S × A → ℝ) :
    greedyPolicyOfQ Q =
      fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose := (rfl)

/-- `Q(s, greedyPolicyOfQ Q s)` attains `valueVec Q s`. -/
theorem apply_greedyPolicyOfQ (Q : S × A → ℝ) (s : S) :
    Q (s, greedyPolicyOfQ Q s) = valueVec Q s :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose_spec.2.symm

/-- Every action value `Q(s, a)` is at most `Q(s, greedyPolicyOfQ Q s)`. -/
theorem le_apply_greedyPolicyOfQ (Q : S × A → ℝ) (s : S) (a : A) :
    Q (s, a) ≤ Q (s, greedyPolicyOfQ Q s) := by
  rw [apply_greedyPolicyOfQ Q s]; exact le_valueVec Q s a

/-- For any greedy policy `π`, `V_Q = Π^π Q`. -/
theorem valueVec_eq_detPolicySelectorMat_mulVec_of_greedy [Fintype S] [DecidableEq S]
    {Q : S × A → ℝ} {π : S → A} (hπ : ∀ s a, Q (s, a) ≤ Q (s, π s)) :
    valueVec Q = detPolicySelectorMat π *ᵥ Q := by
  ext s; rw [detPolicySelectorMat_mulVec]
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hπ s a)
    (le_valueVec Q s (π s))

/-- `V_Q = Π^{π_Q} Q` for the canonical greedy policy `greedyPolicyOfQ Q`. -/
theorem valueVec_eq_detPolicySelectorMat_mulVec [Fintype S] [DecidableEq S] (Q : S × A → ℝ) :
    valueVec Q = detPolicySelectorMat (greedyPolicyOfQ Q) *ᵥ Q :=
  valueVec_eq_detPolicySelectorMat_mulVec_of_greedy (le_apply_greedyPolicyOfQ Q)

variable [Fintype S] (P : S → A → PMF S) (r : S → A → S → ℝ)

/-- Bellman optimality operator `F(Q) = R + γ * P *ᵥ V_Q` on state-action vectors `S × A → ℝ`. -/
def bellmanOptOp (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  expectedReward P r + γ • (stateTransitionMat P *ᵥ valueVec Q)

/-- Definitional unfolding of `bellmanOptOp`. -/
lemma bellmanOptOp_def (γ : ℝ) (Q : S × A → ℝ) :
    bellmanOptOp P r γ Q = expectedReward P r + γ • (stateTransitionMat P *ᵥ valueVec Q) := (rfl)

/-- Evaluation formula for `bellmanOptOp` at a state-action pair `(s, a)`. -/
@[simp]
theorem bellmanOptOp_apply (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    bellmanOptOp P r γ Q sa =
      expectedReward P r sa + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * valueVec Q s' := by
  simp [bellmanOptOp, Matrix.mulVec, dotProduct]

/-- Bridge between `bellmanOptOp` and `ProbabilityTheory.bellmanActionVal`. -/
theorem bellmanOptOp_eq_bellmanActionVal (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    bellmanOptOp P r γ Q sa =
      ProbabilityTheory.bellmanActionVal P (fun s a ↦ expectedReward P r (s, a)) γ
        (valueVec Q) sa.1 sa.2 := by
  rw [bellmanOptOp_apply, ProbabilityTheory.bellmanActionVal_def]

/-- Bridge between `valueVec (bellmanOptOp P r γ Q)` and `ProbabilityTheory.optBellmanOp`. -/
theorem valueVec_bellmanOptOp_eq_optBellmanOp (γ : ℝ) (Q : S × A → ℝ) :
    valueVec (bellmanOptOp P r γ Q) =
      ProbabilityTheory.optBellmanOp P (fun s a ↦ expectedReward P r (s, a)) γ (valueVec Q) := by
  ext s
  simp only [valueVec_apply, ProbabilityTheory.optBellmanOp_apply]
  congr 1; ext a
  exact bellmanOptOp_eq_bellmanActionVal P r γ Q (s, a)

/-- For any greedy policy `π`, `F(Q) = R + γ P Π^π Q`. -/
theorem bellmanOptOp_eq_detPolicySelectorMat_of_greedy [DecidableEq S] (γ : ℝ)
    {Q : S × A → ℝ} {π : S → A} (hπ : ∀ s a, Q (s, a) ≤ Q (s, π s)) :
    bellmanOptOp P r γ Q =
      expectedReward P r + γ • ((stateTransitionMat P * detPolicySelectorMat π) *ᵥ Q) := by
  rw [bellmanOptOp_def, valueVec_eq_detPolicySelectorMat_mulVec_of_greedy hπ,
    Matrix.mulVec_mulVec]

/-- `F(Q) = R + γ P Π^{π_Q} Q` for `π_Q = greedyPolicyOfQ Q`. -/
theorem bellmanOptOp_eq_greedy [DecidableEq S] (γ : ℝ) (Q : S × A → ℝ) :
    bellmanOptOp P r γ Q =
      expectedReward P r +
        γ • ((stateTransitionMat P * detPolicySelectorMat (greedyPolicyOfQ Q)) *ᵥ Q) :=
  bellmanOptOp_eq_detPolicySelectorMat_of_greedy P r γ (le_apply_greedyPolicyOfQ Q)

/-- Supremum-norm Lipschitz bound `‖F(Q) - F(Q')‖_∞ ≤ γ ‖Q - Q'‖_∞` for `γ ≥ 0`. -/
theorem norm_bellmanOptOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q Q' : S × A → ℝ) :
    ‖bellmanOptOp P r γ Q - bellmanOptOp P r γ Q'‖ ≤ γ * ‖Q - Q'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, bellmanOptOp_apply, bellmanOptOp_apply, Real.norm_eq_abs]
  have hdiff : expectedReward P r sa + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * valueVec Q s' -
      (expectedReward P r sa + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * valueVec Q' s') =
      γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * (valueVec Q s' - valueVec Q' s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P sa.1 sa.2 s').toReal * (valueVec Q s' - valueVec Q' s')|
      ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal * (valueVec Q s' - valueVec Q' s')| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P sa.1 sa.2 s').toReal * |valueVec Q s' - valueVec Q' s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * ‖valueVec Q - valueVec Q'‖ :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (valueVec Q - valueVec Q') s')
            ENNReal.toReal_nonneg
    _ = ‖valueVec Q - valueVec Q'‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ ≤ ‖Q - Q'‖ := norm_valueVec_sub_le Q Q'

/-- For `0 ≤ γ < 1`, `bellmanOptOp P r γ` is a `γ`-contraction on `S × A → ℝ`. -/
theorem contractingWith_bellmanOptOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (bellmanOptOp P r γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q Q' ↦ ?_⟩
  change dist (bellmanOptOp P r γ Q) (bellmanOptOp P r γ Q') ≤ γ * dist Q Q'
  simpa only [dist_eq_norm] using norm_bellmanOptOp_sub_le P r hγ₀ Q Q'

/-- Optimal Q-function `Q★`, the unique Banach fixed point of `bellmanOptOp P r γ`. -/
def optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_bellmanOptOp P r hγ₀ hγ₁).fixedPoint (bellmanOptOp P r γ)

/-- Definitional unfolding of `optQValue`. -/
lemma optQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optQValue P r hγ₀ hγ₁ =
      (contractingWith_bellmanOptOp P r hγ₀ hγ₁).fixedPoint (bellmanOptOp P r γ) := (rfl)

/-- Fixed-point equation `F(Q★) = Q★` for `optQValue`. -/
@[simp] theorem bellmanOptOp_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptOp P r γ (optQValue P r hγ₀ hγ₁) = optQValue P r hγ₀ hγ₁ :=
  (contractingWith_bellmanOptOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optQValue`: any fixed point of `bellmanOptOp P r γ` equals `optQValue`. -/
theorem eq_optQValue_of_fixedPt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : bellmanOptOp P r γ Q = Q) : Q = optQValue P r hγ₀ hγ₁ :=
  (contractingWith_bellmanOptOp P r hγ₀ hγ₁).fixedPoint_unique hQ

/-- The greedy value vector of `optQValue` equals `ProbabilityTheory.optValue`. -/
theorem valueVec_optQValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    valueVec (optQValue P r hγ₀ hγ₁) =
      ProbabilityTheory.optValue P (fun s a ↦ expectedReward P r (s, a)) hγ₀ hγ₁ := by
  apply ProbabilityTheory.optValue_unique
  rw [← valueVec_bellmanOptOp_eq_optBellmanOp, bellmanOptOp_optQValue]

end ValueAndBellman

/-! ### Row-Stochasticity, Convex Hull, and Bellman Difference Selector -/

section BellmanSelector

variable {S A : Type*}

/-- Entry formula `(P * Π^μ)_{(s,a), (s',a')} = P(s' | s, a) * μ(a' | s')`. -/
@[simp] theorem stateTransitionMat_mul_policySelectorMat_apply [Fintype S] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (sa sa' : S × A) :
    (stateTransitionMat P * policySelectorMat μ) sa sa' =
      (P sa.1 sa.2 sa'.1).toReal * (μ sa'.1 sa'.2).toReal := by
  simp [Matrix.mul_apply, stateTransitionMat_apply, policySelectorMat_apply]

/-- Every entry of `P * Π^μ` is nonnegative. -/
theorem stateTransitionMat_mul_policySelectorMat_nonneg [Fintype S] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (sa sa' : S × A) :
    0 ≤ (stateTransitionMat P * policySelectorMat μ) sa sa' := by
  rw [stateTransitionMat_mul_policySelectorMat_apply]
  exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `P Π^μ 1 = 1` for every stochastic policy `μ` (`eq:policy-selector-row-stochastic`). -/
theorem stateTransitionMat_mul_policySelectorMat_mulVec_one [Fintype S] [Fintype A]
    [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A) :
    (stateTransitionMat P * policySelectorMat μ) *ᵥ 1 = 1 := by
  rw [← Matrix.mulVec_mulVec, policySelectorMat_mulVec_one, stateTransitionMat_mulVec_one]

/-- For every stochastic policy `μ`, `P Π^μ` is row-stochastic. -/
theorem stateTransitionMat_mul_policySelectorMat_mem_rowStochastic [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (μ : S → PMF A) :
    stateTransitionMat P * policySelectorMat μ ∈ Matrix.rowStochastic ℝ (S × A) :=
  Matrix.mem_rowStochastic.mpr
    ⟨stateTransitionMat_mul_policySelectorMat_nonneg P μ,
     stateTransitionMat_mul_policySelectorMat_mulVec_one P μ⟩

private lemma policySelectorMat_eq_sum_det [Fintype S] [Fintype A] [DecidableEq S]
    (μ : S → PMF A) :
    policySelectorMat μ =
      ∑ π : S → A, (∏ s : S, (μ s (π s)).toReal) • detPolicySelectorMat π := by
  classical
  ext s₀ ⟨s₁, a₀⟩
  rw [Matrix.sum_apply, policySelectorMat_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, detPolicySelectorMat_apply]
  by_cases hs : s₀ = s₁
  · subst hs
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    let f : S → A → ℝ := fun s a ↦
      if s = s₀ then (if a = a₀ then (μ s a).toReal else 0) else (μ s a).toReal
    have hterm : ∀ π : S → A, (∏ s : S, (μ s (π s)).toReal) *
        (if (s₀, a₀) = (s₀, π s₀) then (1 : ℝ) else 0) = ∏ s : S, f s (π s) := by
      intro π
      by_cases hpa : π s₀ = a₀
      · have heq : (s₀, a₀) = (s₀, π s₀) := Prod.ext rfl hpa.symm
        rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), mul_one]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        by_cases hss : s = s₀
        · subst hss; simp [f, hpa]
        · simp [f, hss]
      · have hne : (s₀, a₀) ≠ (s₀, π s₀) := fun h ↦ hpa (congrArg Prod.snd h).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [f, hpa])).symm
    symm
    calc
      ∑ π : S → A, (∏ s : S, (μ s (π s)).toReal) *
          (if (s₀, a₀) = (s₀, π s₀) then (1 : ℝ) else 0)
        = ∑ π : S → A, ∏ s : S, f s (π s) := Finset.sum_congr rfl fun π _ ↦ hterm π
      _ = ∏ s : S, ∑ a : A, f s a := (Fintype.prod_sum f).symm
      _ = ∏ s : S, if s = s₀ then (μ s₀ a₀).toReal else 1 := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            by_cases hss : s = s₀
            · subst hss; simp [f]
            · simp [f, hss, PMF.sum_toReal_eq_one]
      _ = (μ s₀ a₀).toReal := by simp
  · have hne : ∀ π : S → A, (s₁, a₀) ≠ (s₀, π s₀) :=
      fun π h ↦ hs (congrArg Prod.fst h).symm
    simp [hs, hne]

/-- Every stochastic policy selector `Π^μ` lies in the convex hull of deterministic policy
selectors `{Π^π : π : S → A}`. -/
theorem policySelectorMat_mem_convexHull [Finite S] [Finite A] [DecidableEq S]
    (μ : S → PMF A) :
    policySelectorMat μ ∈
      convexHull ℝ (Set.range fun π : S → A ↦ detPolicySelectorMat π) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  refine mem_convexHull_of_exists_fintype (fun π : S → A ↦ ∏ s : S, (μ s (π s)).toReal)
    (fun π ↦ detPolicySelectorMat π)
    (fun π ↦ Finset.prod_nonneg fun s _ ↦ ENNReal.toReal_nonneg) ?_ (fun π ↦ ⟨π, rfl⟩)
    (policySelectorMat_eq_sum_det μ).symm
  calc
    ∑ π : S → A, ∏ s : S, (μ s (π s)).toReal = ∏ s : S, ∑ a : A, (μ s a).toReal :=
        (Fintype.prod_sum (fun s a ↦ (μ s a).toReal)).symm
    _ = ∏ _ : S, (1 : ℝ) := Finset.prod_congr rfl fun s _ ↦ PMF.sum_toReal_eq_one (μ s)
    _ = 1 := Finset.prod_const_one

/-- For every stochastic policy `μ`, `P Π^μ ∈ co{P Π^π : π : S → A}` (`eq:policy-convex-hull`). -/
theorem stateTransitionMat_mul_policySelectorMat_mem_convexHull [Fintype S] [Finite A]
    [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A) :
    stateTransitionMat P * policySelectorMat μ ∈
      convexHull ℝ (Set.range fun π : S → A ↦ stateTransitionMat P * detPolicySelectorMat π) := by
  have := Fintype.ofFinite A
  refine mem_convexHull_of_exists_fintype (fun π : S → A ↦ ∏ s : S, (μ s (π s)).toReal)
    (fun π ↦ stateTransitionMat P * detPolicySelectorMat π)
    (fun π ↦ Finset.prod_nonneg fun s _ ↦ ENNReal.toReal_nonneg) ?_ (fun π ↦ ⟨π, rfl⟩) ?_
  · calc
      ∑ π : S → A, ∏ s : S, (μ s (π s)).toReal = ∏ s : S, ∑ a : A, (μ s a).toReal :=
          (Fintype.prod_sum (fun s a ↦ (μ s a).toReal)).symm
      _ = ∏ _ : S, (1 : ℝ) := Finset.prod_congr rfl fun s _ ↦ PMF.sum_toReal_eq_one (μ s)
      _ = 1 := Finset.prod_const_one
  · conv_rhs => rw [policySelectorMat_eq_sum_det μ, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Matrix.mul_smul]

private lemma bellmanDiffSelector_t_mem_Icc [Fintype A] [Nonempty A]
    (Q Q' : S × A → ℝ) (s : S) :
    let aPos := greedyPolicyOfQ Q s
    let aNeg := greedyPolicyOfQ Q' s
    let d := valueVec Q s - valueVec Q' s
    let uPos := Q (s, aPos) - Q' (s, aPos)
    let uNeg := Q (s, aNeg) - Q' (s, aNeg)
    let t : ℝ := if uPos = uNeg then 1 else (d - uNeg) / (uPos - uNeg)
    0 ≤ t ∧ t ≤ 1 := by
  intro aPos aNeg d uPos uNeg t
  have huNeg : uNeg ≤ d := by
    dsimp [uNeg, d, aNeg]; rw [apply_greedyPolicyOfQ Q' s]
    exact sub_le_sub_right (le_valueVec Q s (greedyPolicyOfQ Q' s)) _
  have huPos : d ≤ uPos := by
    dsimp [uPos, d, aPos]; rw [apply_greedyPolicyOfQ Q s]
    exact sub_le_sub_left (le_valueVec Q' s (greedyPolicyOfQ Q s)) _
  constructor
  · dsimp [t]; split_ifs
    · norm_num
    · exact div_nonneg (sub_nonneg.mpr huNeg) (sub_nonneg.mpr (huNeg.trans huPos))
  · dsimp [t]; split_ifs with h
    · norm_num
    · have hpos : 0 < uPos - uNeg :=
        lt_of_le_of_ne (sub_nonneg.mpr (huNeg.trans huPos)) (Ne.symm (sub_ne_zero.mpr h))
      exact (div_le_one hpos).mpr (sub_le_sub_right huPos uNeg)

/-- Explicit Bellman-difference stochastic policy selector `μ_{Q, Q'}` satisfying
`V_Q - V_{Q'} = Π^{μ_{Q, Q'}} (Q - Q')`. -/
def bellmanDiffSelector [Fintype A] [Nonempty A] (Q Q' : S × A → ℝ) (s : S) : PMF A :=
  let aPos := greedyPolicyOfQ Q s
  let aNeg := greedyPolicyOfQ Q' s
  let d := valueVec Q s - valueVec Q' s
  let uPos := Q (s, aPos) - Q' (s, aPos)
  let uNeg := Q (s, aNeg) - Q' (s, aNeg)
  let t : ℝ := if uPos = uNeg then 1 else (d - uNeg) / (uPos - uNeg)
  PMF.ofFintype
    (fun a ↦
      (by classical exact if a = aPos then ENNReal.ofReal t else 0) +
        (by classical exact if a = aNeg then ENNReal.ofReal (1 - t) else 0))
    (by
      classical
      obtain ⟨ht₀, ht₁⟩ := bellmanDiffSelector_t_mem_Icc Q Q' s
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one])

/-- Pointwise evaluation formula for `bellmanDiffSelector` in `ℝ`. -/
theorem bellmanDiffSelector_apply_toReal [Fintype A] [Nonempty A] [DecidableEq A]
    (Q Q' : S × A → ℝ) (s : S) (a : A) :
    (bellmanDiffSelector Q Q' s a).toReal =
      let aPos := greedyPolicyOfQ Q s
      let aNeg := greedyPolicyOfQ Q' s
      let d := valueVec Q s - valueVec Q' s
      let uPos := Q (s, aPos) - Q' (s, aPos)
      let uNeg := Q (s, aNeg) - Q' (s, aNeg)
      let t := if uPos = uNeg then 1 else (d - uNeg) / (uPos - uNeg)
      (if a = aPos then t else 0) + (if a = aNeg then 1 - t else 0) := by
  classical
  obtain ⟨ht₀, ht₁⟩ := bellmanDiffSelector_t_mem_Icc Q Q' s
  rw [bellmanDiffSelector]; dsimp only; rw [PMF.ofFintype_apply]
  by_cases h1 : a = greedyPolicyOfQ Q s <;> by_cases h2 : a = greedyPolicyOfQ Q' s
  · have h12 : greedyPolicyOfQ Q s = greedyPolicyOfQ Q' s := h1.symm.trans h2
    simp [h1, h12, -valueVec_apply]
  · have h12 : greedyPolicyOfQ Q s ≠ greedyPolicyOfQ Q' s := fun h ↦ h2 (h1.trans h)
    simp [h1, h12, ht₀, -valueVec_apply]
  · have h12 : greedyPolicyOfQ Q' s ≠ greedyPolicyOfQ Q s := fun h ↦ h1 (h2.trans h)
    simp [h2, h12, sub_nonneg.mpr ht₁, -valueVec_apply]
  · simp [h1, h2]

/-- Value-difference selector identity `V_Q - V_{Q'} = Π^{μ_{Q, Q'}}(Q - Q')`
(`eq:value-difference-selector-general`). -/
theorem valueVec_sub_eq_bellmanDiffSelector [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (Q Q' : S × A → ℝ) :
    valueVec Q - valueVec Q' = policySelectorMat (bellmanDiffSelector Q Q') *ᵥ (Q - Q') := by
  classical
  ext s
  rw [Pi.sub_apply, policySelectorMat_mulVec_apply]
  simp_rw [bellmanDiffSelector_apply_toReal, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  set aPos := greedyPolicyOfQ Q s
  set aNeg := greedyPolicyOfQ Q' s
  set d := valueVec Q s - valueVec Q' s
  set uPos := Q (s, aPos) - Q' (s, aPos)
  set uNeg := Q (s, aNeg) - Q' (s, aNeg)
  have huNeg : uNeg ≤ d := by
    dsimp [uNeg, d, aNeg]; rw [apply_greedyPolicyOfQ Q' s]
    exact sub_le_sub_right (le_valueVec Q s (greedyPolicyOfQ Q' s)) _
  have huPos : d ≤ uPos := by
    dsimp [uPos, d, aPos]; rw [apply_greedyPolicyOfQ Q s]
    exact sub_le_sub_left (le_valueVec Q' s (greedyPolicyOfQ Q s)) _
  by_cases h : uPos = uNeg
  · have hd : d = uPos := le_antisymm huPos (h ▸ huNeg)
    simp [h, hd]
  · have hne : uPos - uNeg ≠ 0 := sub_ne_zero.mpr h
    simp only [h, ↓reduceIte]; field_simp [hne]; ring

/-- Existence form of the Bellman value-difference selector
(`lem:bellman_difference_selector`). -/
theorem exists_bellmanDiffSelector [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (Q Q' : S × A → ℝ) :
    ∃ μ : S → PMF A, valueVec Q - valueVec Q' = policySelectorMat μ *ᵥ (Q - Q') :=
  ⟨bellmanDiffSelector Q Q', valueVec_sub_eq_bellmanDiffSelector Q Q'⟩

/-- Bellman-difference selector identity `F(Q) - F(Q') = γ P Π^{μ_{Q, Q'}}(Q - Q')`
(`eq:bellman-difference-selector-general`). -/
theorem bellmanOptOp_sub_eq_bellmanDiffSelector [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] (P : S → A → PMF S) (r : S → A → S → ℝ) (γ : ℝ) (Q Q' : S × A → ℝ) :
    bellmanOptOp P r γ Q - bellmanOptOp P r γ Q' =
      γ • ((stateTransitionMat P * policySelectorMat (bellmanDiffSelector Q Q')) *ᵥ
        (Q - Q')) := by
  rw [bellmanOptOp_def, bellmanOptOp_def, add_sub_add_left_eq_sub, ← smul_sub,
    ← Matrix.mulVec_sub, valueVec_sub_eq_bellmanDiffSelector, Matrix.mulVec_mulVec]

/-- Fixed-point Bellman-difference selector `F(Q) - F(Q★) = γ P Π^{μ_{Q, Q★}}(Q - Q★)`
(`lem:bellman_difference_fixed_point_selector`). -/
theorem bellmanOptOp_sub_bellmanOptOp_optQValue [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Q : S × A → ℝ) :
    bellmanOptOp P r γ Q - bellmanOptOp P r γ (optQValue P r hγ₀ hγ₁) =
      γ • ((stateTransitionMat P *
        policySelectorMat (bellmanDiffSelector Q (optQValue P r hγ₀ hγ₁))) *ᵥ
        (Q - optQValue P r hγ₀ hγ₁)) :=
  bellmanOptOp_sub_eq_bellmanDiffSelector P r γ Q (optQValue P r hγ₀ hγ₁)

/-- Fixed-point Bellman-difference selector `F(Q) - Q★ = γ P Π^{μ_{Q, Q★}}(Q - Q★)`
(`lem:bellman_difference_fixed_point_selector`). -/
theorem bellmanOptOp_sub_optQValue [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Q : S × A → ℝ) :
    bellmanOptOp P r γ Q - optQValue P r hγ₀ hγ₁ =
      γ • ((stateTransitionMat P *
        policySelectorMat (bellmanDiffSelector Q (optQValue P r hγ₀ hγ₁))) *ᵥ
        (Q - optQValue P r hγ₀ hγ₁)) := by
  conv_lhs => rhs; rw [← bellmanOptOp_optQValue P r hγ₀ hγ₁]
  exact bellmanOptOp_sub_bellmanOptOp_optQValue P r hγ₀ hγ₁ Q

end BellmanSelector

/-! ### Orthonormal Complement Basis Existence -/

section OrthonormalComplement

/-- Existence of an orthonormal complement matrix `U ∈ ℝ^{ι × (|ι| - 1)}` for any nonzero vector
`v : ι → ℝ`: `Uᵀ U = I`, `Uᵀ v = 0`, and `U Uᵀ = I - ‖v‖₂⁻² v vᵀ`. -/
theorem exists_orthonormalComplement_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∃ U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ,
      Uᵀ * U = 1 ∧
      Uᵀ *ᵥ v = 0 ∧
      U * Uᵀ = 1 - (∑ i, v i ^ 2)⁻¹ • Matrix.vecMulVec v v := by
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hvE : vE ≠ 0 := fun h ↦ hv (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h)
  have hcard : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    exact hv (Subsingleton.elim v 0)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = (Fintype.card ι - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace]; omega⟩
  let b : OrthonormalBasis (Fin (Fintype.card ι - 1)) ℝ (ℝ ∙ vE)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (Fintype.card ι - 1) hvE
  let U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ ι) i
  refine ⟨U, ?_, ?_, ?_⟩
  · ext j k
    have hjk : inner ℝ (b j : EuclideanSpace ℝ ι) (b k : EuclideanSpace ℝ ι) =
        if j = k then (1 : ℝ) else 0 := by simpa using b.inner_eq_ite j k
    simpa [U, Matrix.mul_apply, PiLp.inner_apply, mul_comm, Matrix.one_apply] using hjk
  · ext j
    have hjv : inner ℝ (b j : EuclideanSpace ℝ ι) vE = 0 :=
      inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).2)
    simpa [U, Matrix.mulVec, dotProduct, PiLp.inner_apply, vE, mul_comm] using hjv
  · ext i k
    let x : EuclideanSpace ℝ ι := EuclideanSpace.single k (1 : ℝ)
    let K : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ vE
    have hrepr : Kᗮ.starProjection x =
        ∑ j : Fin (Fintype.card ι - 1),
          inner ℝ (b j : EuclideanSpace ℝ ι) x • (b j : EuclideanSpace ℝ ι) := by
      have h1 : Kᗮ.orthogonalProjectionOnto x =
          ∑ j, inner ℝ (b j) (Kᗮ.orthogonalProjectionOnto x) • b j :=
        (b.sum_repr' (Kᗮ.orthogonalProjectionOnto x)).symm
      have h2 := congrArg (Subtype.val : Kᗮ → EuclideanSpace ℝ ι) h1
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : inner ℝ (b j : EuclideanSpace ℝ ι) (x - Kᗮ.starProjection x) = 0 :=
        inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero x (b j : EuclideanSpace ℝ ι)
          (b j).2)
      rw [inner_sub_right, sub_eq_zero] at hsub
      change inner ℝ (b j : EuclideanSpace ℝ ι) (Kᗮ.starProjection x) •
          (b j : EuclideanSpace ℝ ι) = _
      rw [hsub]
    have hnormsq : ‖vE‖ ^ 2 = ∑ m : ι, v m ^ 2 := by
      simpa [vE] using EuclideanSpace.real_norm_sq_eq vE
    have hnormsq_ne : ∑ m : ι, v m ^ 2 ≠ 0 := by
      rw [← hnormsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hvE)
    have hprojK : K.starProjection x = ((∑ m : ι, v m ^ 2)⁻¹ * inner ℝ vE x) • vE := by
      have hs := Submodule.smul_starProjection_singleton ℝ (v := vE) x
      simp only [hnormsq] at hs
      have hinv := congrArg (fun z : EuclideanSpace ℝ ι ↦ (∑ m : ι, v m ^ 2)⁻¹ • z) hs
      simpa [smul_smul, hnormsq_ne, mul_assoc] using hinv
    have hprojEq : x - ((∑ m : ι, v m ^ 2)⁻¹ * inner ℝ vE x) • vE =
        ∑ j : Fin (Fintype.card ι - 1),
          inner ℝ (b j : EuclideanSpace ℝ ι) x • (b j : EuclideanSpace ℝ ι) := by
      rwa [Submodule.starProjection_orthogonal_val, hprojK] at hrepr
    simp only [x, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
      one_mul] at hprojEq
    have hcoord := congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) hprojEq
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      EuclideanSpace.single, PiLp.single_apply] at hcoord
    have hUU : (U * Uᵀ) i k = ∑ j : Fin (Fintype.card ι - 1),
        (b j : EuclideanSpace ℝ ι) k * (b j : EuclideanSpace ℝ ι) i := by
      simp [U, Matrix.mul_apply, mul_comm]
    rw [hUU, ← hcoord]
    simp [vE, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm]
    ring

/-- All-ones vector `1_ι : ι → ℝ`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
lemma onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := (rfl)

/-- Pointwise evaluation formula for `onesVec`. -/
@[simp] lemma onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := (rfl)

/-- `onesVec ι` equals `1 : ι → ℝ`. -/
theorem onesVec_eq_one (ι : Type*) : onesVec ι = 1 := (rfl)

/-- Existence of an orthonormal complement matrix `U ∈ ℝ^{ι × (|ι| - 1)}` for the all-ones
vector `onesVec ι`: `Uᵀ U = I`, `Uᵀ 1 = 0`, and `U Uᵀ = I - |ι|⁻¹ 1 1ᵀ`. -/
theorem exists_orthonormalComplement_ones {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ,
      Uᵀ * U = 1 ∧
      Uᵀ *ᵥ onesVec ι = 0 ∧
      U * Uᵀ = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (onesVec ι) (onesVec ι) := by
  have hone : onesVec ι ≠ 0 := by
    intro h; obtain ⟨i⟩ := ‹Nonempty ι›; have := congrFun h i; simp at this
  simpa [onesVec] using exists_orthonormalComplement_vec hone

end OrthonormalComplement

end Papers.arxiv_2607_22627
