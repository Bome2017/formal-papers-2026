module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_16914.Convexification
public import Papers.arxiv_2607_16914.CovarianceSteering
public import Papers.arxiv_2607_16914.EntropyRate
public import Papers.arxiv_2607_16914.VariationalBounds

/-!
# Convex Subproblems for Entropy- and MSE-Constrained Covariance Steering

This module formalizes Section 3.3.4 ("Form of the Convex Subproblem") of Trevor N. Wolf and
Jay W. McMahon, *Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
Distribution Ambiguity* (`arXiv:2607.16914v1`), under standard Lean axioms.

## Main declarations

* `EntropyConstrainedCSProblem`, `IsFeasibleSubproblem1`, `subproblem1Cost`,
  `convex_isFeasibleSubproblem1`, `convexOn_subproblem1Cost`, `subproblem1_fixedPoint_sound`:
  entropy-constrained covariance steering convex subproblem (`eqn:subproblem_form_1`), convexity
  of its feasible set and cost, and zero-slack fixed-point Euler recursion soundness.
* `MSEConstrainedCSProblem`, `IsFeasibleSubproblem2`, `subproblem2Cost`,
  `convex_isFeasibleSubproblem2`, `convexOn_subproblem2Cost`, `subproblem2_node_sound`,
  `subproblem2_fixedPoint_sound`, `subproblem2_initial_node_stationarity_pos`: MSE-constrained
  covariance steering convex subproblem (`eqn:subproblem_form_2`), convexity, and zero-slack
  fixed-point variational MSE soundness.
* `exists_fixedPoint_subproblem1_and_subproblem2_witness`: joint non-vacuity witness on a
  2-state, 1-input, 2-node FOH double-integrator system.

## Source correspondence

* Convex Subproblem #1 (`eqn:subproblem_form_1`): `methods.tex`, Section 3.3.4, lines 606–628.
* Convex Subproblem #2 (`eqn:subproblem_form_2`): `methods.tex`, Section 3.3.4, lines 630–657.

## Formalization Notes

In `methods.tex` (`arXiv:2607.16914v1`), Section 3.3.4:
* In `eqn:subproblem_form_2` (lines 636–645), enforcing `eqn:const_5` (`\psi_k = 0`) at the
  initial node `k = 1` (`k = 0` in zero-based indexing) alongside `R_1^{\mathrm{ub}} = 0` admits
  no zero-slack solution with `\lambda_1 \neq 0`, because `\psi_1(P_1, 0, \lambda_1) > 0` for
  every nonzero `\lambda_1` with `I - 2\lambda_1 P_1 \succ 0` (see
  `mseStationarity_pos_of_zero_entropy` and `subproblem2_initial_node_stationarity_pos`). At
  `k = 1`, the exact zero-entropy MSE bound is the limit `\mathrm{tr}(P_1)` as `\lambda_1 \to 0^+`,
  whereas `eqn:const_5` with `\lambda_k > 0` and zero stationarity slack holds at all
  ambiguity-bearing nodes `k = 2 : N` (`k.val \neq 0`), as formalized in
  `subproblem2_fixedPoint_sound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped Topology ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.Operator RightActions

namespace Papers.arxiv_2607_16914

private lemma convexComb_le_subproblem (a b x₁ x₂ M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ M) (h₂ : x₂ ≤ M) : a * x₁ + b * x₂ ≤ M := by
  calc a * x₁ + b * x₂ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

private lemma frobNorm_affine_sub_le_subproblem {n : ℕ} (Pbar P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    frobNorm ((a • P₁ + b • P₂) - Pbar) ≤ a * frobNorm (P₁ - Pbar) + b * frobNorm (P₂ - Pbar) := by
  have hsub : (a • P₁ + b • P₂) - Pbar = a • (P₁ - Pbar) + b • (P₂ - Pbar) := by
    calc (a • P₁ + b • P₂) - Pbar = (a • P₁ + b • P₂) - (a + b) • Pbar := by rw [hab, one_smul]
      _ = a • (P₁ - Pbar) + b • (P₂ - Pbar) := by simp only [add_smul, smul_sub]; abel
  rw [hsub]
  have htri := frobNorm_add_le (a • (P₁ - Pbar)) (b • (P₂ - Pbar))
  rwa [frobNorm_smul, frobNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri

private lemma abs_affine_sub_le_subproblem (xbar x₁ x₂ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : |(a * x₁ + b * x₂) - xbar| ≤ a * |x₁ - xbar| + b * |x₂ - xbar| := by
  have hsub : (a * x₁ + b * x₂) - xbar = a * (x₁ - xbar) + b * (x₂ - xbar) := by
    calc (a * x₁ + b * x₂) - xbar = (a * x₁ + b * x₂) - (a + b) * xbar := by rw [hab, one_mul]
      _ = a * (x₁ - xbar) + b * (x₂ - xbar) := by ring
  rw [hsub]
  have htri := abs_add_le (a * (x₁ - xbar)) (b * (x₂ - xbar))
  rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri

/-! ### Section 4: Convex Subproblems #1 and #2 & Fixed-Point Soundness -/

/-- Problem parameters for the relative-entropy-constrained covariance steering convex subproblem
with `N` time nodes, `n`-dimensional state, and `m`-dimensional control input. -/
@[ext]
structure EntropyConstrainedCSProblem (n m N : ℕ) where
  /-- Discrete-time state transition matrices `A_k`. -/
  A : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Discrete-time backward-endpoint FOH input matrices `B_k^-`. -/
  B_minus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Discrete-time forward-endpoint FOH input matrices `B_k^+`. -/
  B_plus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Discrete-time process noise covariance matrices `D_k`. -/
  D : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Time step sizes `\Delta t_k`. -/
  dt : Fin (N - 1) → ℝ
  /-- Initial state covariance matrix `P_1^*`. -/
  P_init : Matrix (Fin n) (Fin n) ℝ
  /-- Terminal target state covariance upper bound `P_N^*`. -/
  P_term : Matrix (Fin n) (Fin n) ℝ
  /-- Isotropic diffusion noise intensity `\sigma`. -/
  σ : ℝ
  /-- Coordinate Hessian matrices `H_k^i` of the nonlinear drift along the reference trajectory. -/
  H : Fin (N - 1) → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Terminal relative entropy upper bound threshold `{R_N^{\mathrm{ub}}}^*`. -/
  R_ub_max : ℝ

/-- Projection of `EntropyConstrainedCSProblem` onto `StandardCovarianceSteeringProblem`. -/
def EntropyConstrainedCSProblem.toStandardCS {n m N : ℕ}
    (prob : EntropyConstrainedCSProblem n m N) : StandardCovarianceSteeringProblem n m N where
  A := prob.A; B_minus := prob.B_minus; B_plus := prob.B_plus
  D := prob.D; dt := prob.dt; P_init := prob.P_init; P_term := prob.P_term

/-- Feasibility predicate for Convex Subproblem #1 (`eqn:subproblem_form_1`): enforces standard
FOH covariance steering (`eqn:const_1`, `eqn:const_2`, initial equality, terminal LMI, node
positivity), linearized relative entropy dynamics (`eqn:const_3`) with slack `omega`,
`R_ub 0 = 0`, `R_ub_{N-1} ≤ R_ub_max`, and Frobenius trust-region
`frobNorm (P k - Pbar k) ≤ eta`. -/
def IsFeasibleSubproblem1 {n m N : ℕ} [NeZero N]
    (prob : EntropyConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (R_ub omega : Fin N → ℝ) : Prop :=
  IsFeasibleStandardCS prob.toStandardCS P Y U ∧
  (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = klRateLinearizedStep prob.σ (prob.H k)
    (prob.dt k) (R_ub ⟨k.val, by omega⟩) (omega ⟨k.val, by omega⟩)
    (Pbar ⟨k.val, by omega⟩) (P ⟨k.val, by omega⟩)) ∧
  R_ub 0 = 0 ∧ R_ub ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ prob.R_ub_max ∧
  (∀ k : Fin N, frobNorm (P k - Pbar k) ≤ eta)

theorem isFeasibleSubproblem1_def {n m N : ℕ} [NeZero N]
    (prob : EntropyConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (R_ub omega : Fin N → ℝ) :
    IsFeasibleSubproblem1 prob Pbar eta P Y U R_ub omega ↔
      IsFeasibleStandardCS prob.toStandardCS P Y U ∧
      (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = klRateLinearizedStep prob.σ (prob.H k)
        (prob.dt k) (R_ub ⟨k.val, by omega⟩) (omega ⟨k.val, by omega⟩)
        (Pbar ⟨k.val, by omega⟩) (P ⟨k.val, by omega⟩)) ∧
      R_ub 0 = 0 ∧ R_ub ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ prob.R_ub_max ∧
      (∀ k : Fin N, frobNorm (P k - Pbar k) ≤ eta) := Iff.rfl

/-- Convex combinations of feasible trajectories remain feasible in Convex Subproblem #1. -/
theorem isFeasibleSubproblem1_convexComb {n m N : ℕ} [NeZero N]
    (prob : EntropyConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    {P₁ P₂ : Fin N → Matrix (Fin n) (Fin n) ℝ} {Y₁ Y₂ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    {U₁ U₂ : Fin N → Matrix (Fin m) (Fin n) ℝ} {R₁ R₂ omega₁ omega₂ : Fin N → ℝ}
    (h₁ : IsFeasibleSubproblem1 prob Pbar eta P₁ Y₁ U₁ R₁ omega₁)
    (h₂ : IsFeasibleSubproblem1 prob Pbar eta P₂ Y₂ U₂ R₂ omega₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleSubproblem1 prob Pbar eta (a • P₁ + b • P₂) (a • Y₁ + b • Y₂)
      (a • U₁ + b • U₂) (a • R₁ + b • R₂) (a • omega₁ + b • omega₂) := by
  rcases h₁ with ⟨hcs₁, hkl₁, hR0₁, hRmax₁, htr₁⟩
  rcases h₂ with ⟨hcs₂, hkl₂, hR0₂, hRmax₂, htr₂⟩
  refine ⟨isFeasibleStandardCS_convexComb prob.toStandardCS hcs₁ hcs₂ ha hb hab,
    fun k ↦ ?_, ?_, ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hkl₁ k, hkl₂ k, klRateLinearizedStep_affine (hab := hab)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR0₁, hR0₂, mul_zero, add_zero]
  · let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
    exact convexComb_le_subproblem a b (R₁ last) (R₂ last) prob.R_ub_max ha hb hab hRmax₁ hRmax₂
  · simp only [Pi.add_apply, Pi.smul_apply]
    exact (frobNorm_affine_sub_le_subproblem (Pbar k) (P₁ k) (P₂ k) ha hb hab).trans
      (convexComb_le_subproblem a b _ _ eta ha hb hab (htr₁ k) (htr₂ k))

/-- The feasible trajectory set of Convex Subproblem #1 is convex. -/
theorem convex_isFeasibleSubproblem1 {n m N : ℕ} [NeZero N]
    (prob : EntropyConstrainedCSProblem n m N) (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (eta : ℝ) :
    Convex ℝ { Z : (Fin N → Matrix (Fin n) (Fin n) ℝ) × (Fin N → Matrix (Fin m) (Fin m) ℝ) ×
        (Fin N → Matrix (Fin m) (Fin n) ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsFeasibleSubproblem1 prob Pbar eta Z.1 Z.2.1 Z.2.2.1 Z.2.2.2.1 Z.2.2.2.2 } :=
  fun ⟨_, _, _, _, _⟩ h₁ ⟨_, _, _, _, _⟩ h₂ _ _ ha hb hab ↦
    isFeasibleSubproblem1_convexComb prob Pbar eta h₁ h₂ ha hb hab

/-- Penalized objective function for Convex Subproblem #1:
`covarianceSteeringCost N dt Y + gamma * ∑ k, |omega k|`. -/
noncomputable def subproblem1Cost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (gamma : ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) (omega : Fin N → ℝ) : ℝ :=
  covarianceSteeringCost N dt Y + gamma * ∑ k : Fin N, |omega k|

theorem subproblem1Cost_def {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (gamma : ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) (omega : Fin N → ℝ) :
    subproblem1Cost N dt gamma Y omega =
      covarianceSteeringCost N dt Y + gamma * ∑ k : Fin N, |omega k| := rfl

/-- Convexity of `subproblem1Cost` on `Set.univ` whenever `0 ≤ gamma`. -/
theorem convexOn_subproblem1Cost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    ConvexOn ℝ Set.univ
      (fun Z : (Fin N → Matrix (Fin m) (Fin m) ℝ) × (Fin N → ℝ) ↦
        subproblem1Cost N dt gamma Z.1 Z.2) := by
  refine ⟨convex_univ, fun ⟨Y₁, omega₁⟩ _ ⟨Y₂, omega₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, subproblem1Cost_def,
    covarianceSteeringCost_add, covarianceSteeringCost_smul, smul_eq_mul]
  have hsum : ∑ k : Fin N, |(a • omega₁ + b • omega₂) k| ≤
      a * ∑ k : Fin N, |omega₁ k| + b * ∑ k : Fin N, |omega₂ k| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero] using
      abs_affine_sub_le_subproblem 0 (omega₁ k) (omega₂ k) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum hgamma; linarith

/-- Soundness of a zero-slack fixed point (`P = Pbar`, `omega = 0`) of Convex Subproblem #1:
`R_ub` satisfies the exact nonlinear Euler recursion, is nondecreasing and nonnegative, equals
the cumulative sum of rate increments, and satisfies `R_ub (N - 1) ≤ R_ub_max`. -/
theorem subproblem1_fixedPoint_sound {n m N : ℕ} [NeZero N]
    (prob : EntropyConstrainedCSProblem n m N) (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (R_ub omega : Fin N → ℝ)
    (hfeas : IsFeasibleSubproblem1 prob Pbar eta P Y U R_ub omega)
    (hfixP : P = Pbar) (homega : omega = 0)
    (hdt : ∀ k : Fin (N - 1), 0 ≤ prob.dt k)
    (hH : ∀ (k : Fin (N - 1)) (i : Fin n), (prob.H k i).IsHermitian) :
    (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = R_ub ⟨k.val, by omega⟩ +
      prob.dt k * klRateGaussianClosedForm prob.σ (prob.H k) (P ⟨k.val, by omega⟩)) ∧
    Monotone R_ub ∧ (∀ k : Fin N, 0 ≤ R_ub k) ∧
    (∀ k : Fin N, R_ub k = ∑ j : Fin k.val, prob.dt ⟨j.val, by omega⟩ *
      klRateGaussianClosedForm prob.σ (prob.H ⟨j.val, by omega⟩) (P ⟨j.val, by omega⟩)) ∧
    R_ub ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ prob.R_ub_max := by
  rcases hfeas with ⟨⟨_, _, _, _, hP_psd⟩, hkl, hR0, hRmax, _⟩
  have heuler : ∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = R_ub ⟨k.val, by omega⟩ +
      prob.dt k * klRateGaussianClosedForm prob.σ (prob.H k) (P ⟨k.val, by omega⟩) := fun k ↦ by
    have hk := hkl k; rw [← hfixP, homega] at hk
    simpa only [Pi.zero_apply, klRateLinearizedStep_self] using hk
  have hstep_le : ∀ k : Fin (N - 1), R_ub ⟨k.val, by omega⟩ ≤ R_ub ⟨k.val + 1, by omega⟩ :=
    fun k ↦ by
      rw [heuler k]
      exact le_add_of_nonneg_right (mul_nonneg (hdt k)
        (klRateGaussianClosedForm_nonneg prob.σ (hH k) (hP_psd ⟨k.val, by omega⟩)))
  have hmono_nat : ∀ a b : ℕ, a ≤ b → ∀ (ha : a < N) (hb : b < N), R_ub ⟨a, ha⟩ ≤ R_ub ⟨b, hb⟩ :=
    fun a b hab ↦ by
      induction hab with
      | refl => intro ha hb; rw [show (⟨a, ha⟩ : Fin N) = ⟨a, hb⟩ from Fin.ext rfl]
      | @step c _ ih =>
        intro ha hc; exact (ih ha (Nat.lt_of_succ_lt hc)).trans (hstep_le ⟨c, by omega⟩)
  have hmono : Monotone R_ub := fun a b hab ↦ hmono_nat a.val b.val hab a.isLt b.isLt
  have hnonneg : ∀ k : Fin N, 0 ≤ R_ub k := fun k ↦ by simpa only [hR0] using hmono (Fin.zero_le k)
  have hsum_nat : ∀ m : ℕ, ∀ (hm : m < N), R_ub ⟨m, hm⟩ = ∑ j : Fin m,
      prob.dt ⟨j.val, by omega⟩ *
        klRateGaussianClosedForm prob.σ (prob.H ⟨j.val, by omega⟩) (P ⟨j.val, by omega⟩) :=
    fun m ↦ by
      induction m with
      | zero => intro hm; rw [show (⟨0, hm⟩ : Fin N) = 0 from Fin.ext rfl, hR0]; simp
      | succ m ih =>
        intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (Nat.lt_of_succ_lt hm)]; exact heuler ⟨m, by omega⟩
  exact ⟨heuler, hmono, hnonneg, fun k ↦ hsum_nat k.val k.isLt, hRmax⟩

/-- Problem parameters for the MSE-constrained covariance steering convex subproblem with
`N` time nodes, `n`-dimensional state, and `m`-dimensional control input. -/
@[ext]
structure MSEConstrainedCSProblem (n m N : ℕ) where
  /-- Discrete-time state transition matrices `A_k`. -/
  A : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Discrete-time backward-endpoint FOH input matrices `B_k^-`. -/
  B_minus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Discrete-time forward-endpoint FOH input matrices `B_k^+`. -/
  B_plus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Discrete-time process noise covariance matrices `D_k`. -/
  D : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Time step sizes `\Delta t_k`. -/
  dt : Fin (N - 1) → ℝ
  /-- Initial state covariance matrix `P_1^*`. -/
  P_init : Matrix (Fin n) (Fin n) ℝ
  /-- Isotropic diffusion noise intensity `\sigma`. -/
  σ : ℝ
  /-- Coordinate Hessian matrices `H_k^i` of the nonlinear drift along the reference trajectory. -/
  H : Fin (N - 1) → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Prescribed mean squared error upper bound threshold `\mathrm{MSE}^*`. -/
  mseMax : ℝ

/-- Projection of `MSEConstrainedCSProblem` onto `StandardCovarianceSteeringProblem` given a
terminal covariance bound `P_term`. -/
def MSEConstrainedCSProblem.toStandardCS {n m N : ℕ}
    (prob : MSEConstrainedCSProblem n m N) (P_term : Matrix (Fin n) (Fin n) ℝ) :
    StandardCovarianceSteeringProblem n m N where
  A := prob.A; B_minus := prob.B_minus; B_plus := prob.B_plus
  D := prob.D; dt := prob.dt; P_init := prob.P_init; P_term := P_term

/-- Feasibility predicate for Convex Subproblem #2 (`eqn:subproblem_form_2`): enforces
`eqn:const_1`, `eqn:const_2`, `P 0 = P_init`, `(P k).PosSemidef`, `eqn:const_3` with slack
`omega`, `eqn:const_4` with slack `nu`, `eqn:const_5` with slack `nu'`, `eps_ub k ≤ mseMax`,
`R_ub 0 = 0`, and trust-region `frobNorm (P k - Pbar k) + |lam k - lamBar k| + |R_ub k - Rbar k| ≤
eta`. -/
def IsFeasibleSubproblem2 {n m N : ℕ} [NeZero N] (prob : MSEConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (lamBar Rbar : Fin N → ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (lam R_ub eps_ub omega nu nu' : Fin N → ℝ) : Prop :=
  (∀ k : Fin (N - 1), P ⟨k.val + 1, by omega⟩ = fohCovStep (prob.A k) (prob.B_minus k)
    (prob.B_plus k) (prob.D k) (P ⟨k.val, by omega⟩) (U ⟨k.val, by omega⟩)
    (Y ⟨k.val, by omega⟩) (U ⟨k.val + 1, by omega⟩) (Y ⟨k.val + 1, by omega⟩)) ∧
  (∀ k : Fin N, (schurLMI (P k) (U k) (Y k)).PosSemidef) ∧
  P 0 = prob.P_init ∧ (∀ k : Fin N, (P k).PosSemidef) ∧
  (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = klRateLinearizedStep prob.σ (prob.H k)
    (prob.dt k) (R_ub ⟨k.val, by omega⟩) (omega ⟨k.val, by omega⟩)
    (Pbar ⟨k.val, by omega⟩) (P ⟨k.val, by omega⟩)) ∧
  (∀ k : Fin N, mseLinearizedEq (Pbar k) (Rbar k) (lamBar k)
    (P k) (R_ub k) (lam k) (eps_ub k) (nu k)) ∧
  (∀ k : Fin N, mseStationarityLinearizedEq (Pbar k) (Rbar k) (lamBar k)
    (P k) (R_ub k) (lam k) (nu' k)) ∧
  (∀ k : Fin N, eps_ub k ≤ prob.mseMax) ∧ R_ub 0 = 0 ∧
  (∀ k : Fin N, frobNorm (P k - Pbar k) + |lam k - lamBar k| + |R_ub k - Rbar k| ≤ eta)

theorem isFeasibleSubproblem2_def {n m N : ℕ} [NeZero N] (prob : MSEConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (lamBar Rbar : Fin N → ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (lam R_ub eps_ub omega nu nu' : Fin N → ℝ) :
    IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P Y U lam R_ub eps_ub omega nu nu' ↔
      (∀ k : Fin (N - 1), P ⟨k.val + 1, by omega⟩ = fohCovStep (prob.A k) (prob.B_minus k)
        (prob.B_plus k) (prob.D k) (P ⟨k.val, by omega⟩) (U ⟨k.val, by omega⟩)
        (Y ⟨k.val, by omega⟩) (U ⟨k.val + 1, by omega⟩) (Y ⟨k.val + 1, by omega⟩)) ∧
      (∀ k : Fin N, (schurLMI (P k) (U k) (Y k)).PosSemidef) ∧
      P 0 = prob.P_init ∧ (∀ k : Fin N, (P k).PosSemidef) ∧
      (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = klRateLinearizedStep prob.σ (prob.H k)
        (prob.dt k) (R_ub ⟨k.val, by omega⟩) (omega ⟨k.val, by omega⟩)
        (Pbar ⟨k.val, by omega⟩) (P ⟨k.val, by omega⟩)) ∧
      (∀ k : Fin N, mseLinearizedEq (Pbar k) (Rbar k) (lamBar k)
        (P k) (R_ub k) (lam k) (eps_ub k) (nu k)) ∧
      (∀ k : Fin N, mseStationarityLinearizedEq (Pbar k) (Rbar k) (lamBar k)
        (P k) (R_ub k) (lam k) (nu' k)) ∧
      (∀ k : Fin N, eps_ub k ≤ prob.mseMax) ∧ R_ub 0 = 0 ∧
      (∀ k : Fin N, frobNorm (P k - Pbar k) + |lam k - lamBar k| + |R_ub k - Rbar k| ≤ eta) :=
  Iff.rfl

/-- Convex combinations of feasible trajectories remain feasible in Convex Subproblem #2. -/
theorem isFeasibleSubproblem2_convexComb {n m N : ℕ} [NeZero N]
    (prob : MSEConstrainedCSProblem n m N) (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamBar Rbar : Fin N → ℝ) (eta : ℝ)
    {P₁ P₂ : Fin N → Matrix (Fin n) (Fin n) ℝ} {Y₁ Y₂ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    {U₁ U₂ : Fin N → Matrix (Fin m) (Fin n) ℝ}
    {lam₁ lam₂ R₁ R₂ eps₁ eps₂ omega₁ omega₂ nu₁ nu₂ nu₁' nu₂' : Fin N → ℝ}
    (h₁ : IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P₁ Y₁ U₁ lam₁ R₁ eps₁ omega₁ nu₁ nu₁')
    (h₂ : IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P₂ Y₂ U₂ lam₂ R₂ eps₂ omega₂ nu₂ nu₂')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta (a • P₁ + b • P₂) (a • Y₁ + b • Y₂)
      (a • U₁ + b • U₂) (a • lam₁ + b • lam₂) (a • R₁ + b • R₂) (a • eps₁ + b • eps₂)
      (a • omega₁ + b • omega₂) (a • nu₁ + b • nu₂) (a • nu₁' + b • nu₂') := by
  rcases h₁ with ⟨hdyn₁, hlmi₁, hinit₁, hpsd₁, hkl₁, hmse₁, hstat₁, heps₁, hR0₁, htr₁⟩
  rcases h₂ with ⟨hdyn₂, hlmi₂, hinit₂, hpsd₂, hkl₂, hmse₂, hstat₂, heps₂, hR0₂, htr₂⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]; rw [hdyn₁ k, hdyn₂ k, fohCovStep_affine (hab := hab)]
  · simp only [Pi.add_apply, Pi.smul_apply]; rw [schurLMI_add, schurLMI_smul, schurLMI_smul]
    exact ((hlmi₁ k).smul ha).add ((hlmi₂ k).smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply, hinit₁, hinit₂, ← add_smul, hab, one_smul]
  · simp only [Pi.add_apply, Pi.smul_apply]; exact ((hpsd₁ k).smul ha).add ((hpsd₂ k).smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hkl₁ k, hkl₂ k, klRateLinearizedStep_affine (hab := hab)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact mseLinearizedEq_affine (Pbar k) (Rbar k) (lamBar k) (P₁ k) (P₂ k) (R₁ k) (R₂ k)
      (lam₁ k) (lam₂ k) (eps₁ k) (eps₂ k) (nu₁ k) (nu₂ k) (hmse₁ k) (hmse₂ k) hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact mseStationarityLinearizedEq_affine (Pbar k) (Rbar k) (lamBar k)
      (P₁ k) (P₂ k) (R₁ k) (R₂ k) (lam₁ k) (lam₂ k) (nu₁' k) (nu₂' k) (hstat₁ k) (hstat₂ k) hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convexComb_le_subproblem a b (eps₁ k) (eps₂ k) prob.mseMax ha hb hab (heps₁ k) (heps₂ k)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR0₁, hR0₂, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hP := frobNorm_affine_sub_le_subproblem (Pbar k) (P₁ k) (P₂ k) ha hb hab
    have hL := abs_affine_sub_le_subproblem (lamBar k) (lam₁ k) (lam₂ k) ha hb hab
    have hR := abs_affine_sub_le_subproblem (Rbar k) (R₁ k) (R₂ k) ha hb hab
    exact (show frobNorm ((a • P₁ k + b • P₂ k) - Pbar k) +
        |(a * lam₁ k + b * lam₂ k) - lamBar k| + |(a * R₁ k + b * R₂ k) - Rbar k| ≤
        a * (frobNorm (P₁ k - Pbar k) + |lam₁ k - lamBar k| + |R₁ k - Rbar k|) +
        b * (frobNorm (P₂ k - Pbar k) + |lam₂ k - lamBar k| + |R₂ k - Rbar k|) by linarith).trans
      (convexComb_le_subproblem a b _ _ eta ha hb hab (htr₁ k) (htr₂ k))

/-- The feasible trajectory set of Convex Subproblem #2 is convex. -/
theorem convex_isFeasibleSubproblem2 {n m N : ℕ} [NeZero N]
    (prob : MSEConstrainedCSProblem n m N) (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamBar Rbar : Fin N → ℝ) (eta : ℝ) :
    Convex ℝ { Z : (Fin N → Matrix (Fin n) (Fin n) ℝ) × (Fin N → Matrix (Fin m) (Fin m) ℝ) ×
        (Fin N → Matrix (Fin m) (Fin n) ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
        (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta
        Z.1 Z.2.1 Z.2.2.1 Z.2.2.2.1 Z.2.2.2.2.1 Z.2.2.2.2.2.1
        Z.2.2.2.2.2.2.1 Z.2.2.2.2.2.2.2.1 Z.2.2.2.2.2.2.2.2 } :=
  fun ⟨_, _, _, _, _, _, _, _, _⟩ h₁ ⟨_, _, _, _, _, _, _, _, _⟩ h₂ _ _ ha hb hab ↦
    isFeasibleSubproblem2_convexComb prob Pbar lamBar Rbar eta h₁ h₂ ha hb hab

/-- Penalized objective function for Convex Subproblem #2:
`covarianceSteeringCost N dt Y + gamma * ∑ k, (|omega k| + |nu k| + |nu' k|)`. -/
noncomputable def subproblem2Cost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (gamma : ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) (omega nu nu' : Fin N → ℝ) : ℝ :=
  covarianceSteeringCost N dt Y + gamma * ∑ k : Fin N, (|omega k| + |nu k| + |nu' k|)

theorem subproblem2Cost_def {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (gamma : ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) (omega nu nu' : Fin N → ℝ) :
    subproblem2Cost N dt gamma Y omega nu nu' =
      covarianceSteeringCost N dt Y + gamma * ∑ k : Fin N, (|omega k| + |nu k| + |nu' k|) := rfl

/-- Convexity of `subproblem2Cost` on `Set.univ` whenever `0 ≤ gamma`. -/
theorem convexOn_subproblem2Cost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    ConvexOn ℝ Set.univ
      (fun Z : (Fin N → Matrix (Fin m) (Fin m) ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        subproblem2Cost N dt gamma Z.1 Z.2.1 Z.2.2.1 Z.2.2.2) := by
  refine ⟨convex_univ, fun ⟨Y₁, omega₁, nu₁, nu₁'⟩ _ ⟨Y₂, omega₂, nu₂, nu₂'⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, subproblem2Cost_def,
    covarianceSteeringCost_add, covarianceSteeringCost_smul, smul_eq_mul]
  have hsum : ∑ k : Fin N, (|(a • omega₁ + b • omega₂) k| + |(a • nu₁ + b • nu₂) k| +
      |(a • nu₁' + b • nu₂') k|) ≤ a * ∑ k : Fin N, (|omega₁ k| + |nu₁ k| + |nu₁' k|) +
        b * ∑ k : Fin N, (|omega₂ k| + |nu₂ k| + |nu₂' k|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := abs_affine_sub_le_subproblem 0 (omega₁ k) (omega₂ k) ha hb hab
    have h2 := abs_affine_sub_le_subproblem 0 (nu₁ k) (nu₂ k) ha hb hab
    have h3 := abs_affine_sub_le_subproblem 0 (nu₁' k) (nu₂' k) ha hb hab
    simp only [sub_zero] at h1 h2 h3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hgamma; linarith

private lemma mse_bound_from_kl_le {n : ℕ}
    (π_k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (xStar_k : EuclideanSpace ℝ (Fin n))
    {P_k : Matrix (Fin n) (Fin n) ℝ} (hP_pd : P_k.PosDef)
    {lam_k R_k eps_k mseMax : ℝ} (hlam : 0 < lam_k) (hPos : (1 - (2 * lam_k) • P_k).PosDef)
    (heps_eq : eps_k = mseUpperBound P_k R_k lam_k)
    (heps_le : eps_k ≤ mseMax) (hR_nonneg : 0 ≤ R_k)
    (hint : Integrable (fun x ↦ ‖x - xStar_k‖ ^ 2) π_k)
    (hkl : klDiv (π_k : Measure (EuclideanSpace ℝ (Fin n)))
      (multivariateGaussian xStar_k P_k) ≤ ENNReal.ofReal R_k) :
    ∫ x, ‖x - xStar_k‖ ^ 2 ∂π_k ≤ eps_k ∧ eps_k ≤ mseMax := by
  have hub := gaussian_mse_upper_bound π_k xStar_k hP_pd.posSemidef hlam hPos hint
    (lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne
  have hkl_toReal := ENNReal.toReal_le_of_le_ofReal hR_nonneg hkl
  have hmono_R : mseUpperBound P_k (klDiv (π_k : Measure (EuclideanSpace ℝ (Fin n)))
      (multivariateGaussian xStar_k P_k)).toReal lam_k ≤ mseUpperBound P_k R_k lam_k := by
    rw [mseUpperBound_def, mseUpperBound_def]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hkl_toReal _) (inv_nonneg.2 hlam.le)
  exact ⟨hub.trans (hmono_R.trans_eq heps_eq.symm), heps_le⟩

/-- Nodewise soundness at any zero-slack fixed-point node `k` of Convex Subproblem #2:
recovers the exact variational MSE bound, stationarity `\psi_k = 0`, global optimality of
`\lambda_k`, and true MSE bound `∫ ‖x - x*_k‖^2 d\pi_k ≤ \epsilon_k^{\mathrm{ub}} ≤
\mathrm{MSE}^*`. -/
theorem subproblem2_node_sound {n m N : ℕ} [NeZero N] (prob : MSEConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (lamBar Rbar : Fin N → ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (lam R_ub eps_ub omega nu nu' : Fin N → ℝ)
    (hfeas : IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P Y U lam R_ub eps_ub omega nu nu')
    (k : Fin N) (hPk : P k = Pbar k) (hlamk : lam k = lamBar k) (hRk : R_ub k = Rbar k)
    (hnuk : nu k = 0) (hnu'k : nu' k = 0) (hn : 0 < n) (hP_pd : (P k).PosDef)
    (hlam_pos : 0 < lam k) (hPos : (1 - (2 * lam k) • P k).PosDef) :
    eps_ub k = mseUpperBound (P k) (R_ub k) (lam k) ∧
    mseStationarity (P k) (R_ub k) (lam k) = 0 ∧
    IsMinOn (mseUpperBound (P k) (R_ub k))
      {l : ℝ | 0 < l ∧ (1 - (2 * l) • P k).PosDef} (lam k) ∧
    (∀ (π_k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (xStar_k : EuclideanSpace ℝ (Fin n)),
      Integrable (fun x ↦ ‖x - xStar_k‖ ^ 2) π_k →
      klDiv (π_k : Measure (EuclideanSpace ℝ (Fin n)))
        (multivariateGaussian xStar_k (P k)) ≤ ENNReal.ofReal (R_ub k) →
      ∫ x, ‖x - xStar_k‖ ^ 2 ∂π_k ≤ eps_ub k ∧ eps_ub k ≤ prob.mseMax) := by
  rcases hfeas with ⟨_, _, _, _, _, hmse, hstat, heps, _, _⟩
  have heps_eq : eps_ub k = mseUpperBound (P k) (R_ub k) (lam k) := by
    have hk := hmse k; rwa [← hPk, ← hRk, ← hlamk, hnuk, mseLinearizedEq_self] at hk
  have hstat_eq : mseStationarity (P k) (R_ub k) (lam k) = 0 := by
    have hk := hstat k; rwa [← hPk, ← hRk, ← hlamk, hnu'k, mseStationarityLinearizedEq_self] at hk
  exact ⟨heps_eq, hstat_eq,
    (isMinOn_mseUpperBound_of_mseStationarity_eq_zero hn hP_pd hlam_pos hPos hstat_eq).1,
    fun π_k xStar_k hint hkl ↦ mse_bound_from_kl_le π_k xStar_k hP_pd hlam_pos hPos heps_eq
      (heps k) (pos_of_mseStationarity_eq_zero hn hP_pd hlam_pos.ne' hPos hstat_eq).le hint hkl⟩

/-- Soundness of a fixed point (`P = Pbar`, `lam = lamBar`, `R_ub = Rbar`, `omega = 0`, `nu = 0`,
and `nu' k = 0` for all ambiguity-bearing nodes `k.val ≠ 0`) of Convex Subproblem #2:
recovers the exact nonlinear Euler recursion for `R_ub`, exact variational MSE upper bounds at all
nodes, first-order stationarity and global optimality of `\lambda_k` for `k.val ≠ 0`, and
delivery MSE satisfaction `∫ ‖x - x*_k‖^2 d\pi_k ≤ \epsilon_k^{\mathrm{ub}} ≤ \mathrm{MSE}^*` for
all ambiguity-set distributions at every node `k`. -/
theorem subproblem2_fixedPoint_sound {n m N : ℕ} [NeZero N] (prob : MSEConstrainedCSProblem n m N)
    (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ) (lamBar Rbar : Fin N → ℝ) (eta : ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) (lam R_ub eps_ub omega nu nu' : Fin N → ℝ)
    (hfeas : IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P Y U lam R_ub eps_ub omega nu nu')
    (hfixP : P = Pbar) (hfixLam : lam = lamBar) (hfixR : R_ub = Rbar)
    (homega : omega = 0) (hnu : nu = 0) (hnu' : ∀ k : Fin N, k.val ≠ 0 → nu' k = 0)
    (hn : 0 < n) (hP_pd : ∀ k : Fin N, (P k).PosDef)
    (hlam : ∀ k : Fin N, 0 < lam k) (hPos : ∀ k : Fin N, (1 - (2 * lam k) • P k).PosDef) :
    (∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = R_ub ⟨k.val, by omega⟩ +
      prob.dt k * klRateGaussianClosedForm prob.σ (prob.H k) (P ⟨k.val, by omega⟩)) ∧
    (∀ k : Fin N, eps_ub k = mseUpperBound (P k) (R_ub k) (lam k)) ∧
    (∀ k : Fin N, k.val ≠ 0 → mseStationarity (P k) (R_ub k) (lam k) = 0) ∧
    (∀ k : Fin N, k.val ≠ 0 →
      IsMinOn (mseUpperBound (P k) (R_ub k))
        {l : ℝ | 0 < l ∧ (1 - (2 * l) • P k).PosDef} (lam k)) ∧
    (∀ (k : Fin N) (π_k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
      (xStar_k : EuclideanSpace ℝ (Fin n)), Integrable (fun x ↦ ‖x - xStar_k‖ ^ 2) π_k →
      klDiv (π_k : Measure (EuclideanSpace ℝ (Fin n)))
        (multivariateGaussian xStar_k (P k)) ≤ ENNReal.ofReal (R_ub k) →
      ∫ x, ‖x - xStar_k‖ ^ 2 ∂π_k ≤ eps_ub k ∧ eps_ub k ≤ prob.mseMax) := by
  have heuler : ∀ k : Fin (N - 1), R_ub ⟨k.val + 1, by omega⟩ = R_ub ⟨k.val, by omega⟩ +
      prob.dt k * klRateGaussianClosedForm prob.σ (prob.H k) (P ⟨k.val, by omega⟩) := fun k ↦ by
    have hk := hfeas.2.2.2.2.1 k; rw [← hfixP, homega] at hk
    simpa only [Pi.zero_apply, klRateLinearizedStep_self] using hk
  have heps_all : ∀ k : Fin N, eps_ub k = mseUpperBound (P k) (R_ub k) (lam k) := fun k ↦ by
    have hk := hfeas.2.2.2.2.2.1 k
    rwa [← hfixP, ← hfixR, ← hfixLam, hnu, Pi.zero_apply, mseLinearizedEq_self] at hk
  have hnode : ∀ k : Fin N, k.val ≠ 0 → mseStationarity (P k) (R_ub k) (lam k) = 0 ∧
      IsMinOn (mseUpperBound (P k) (R_ub k))
        {l : ℝ | 0 < l ∧ (1 - (2 * l) • P k).PosDef} (lam k) := fun k hk0 ↦ by
    have hn' := subproblem2_node_sound prob Pbar lamBar Rbar eta P Y U lam R_ub eps_ub
      omega nu nu' hfeas k (congrFun hfixP k) (congrFun hfixLam k) (congrFun hfixR k)
      (congrFun hnu k) (hnu' k hk0) hn (hP_pd k) (hlam k) (hPos k)
    exact ⟨hn'.2.1, hn'.2.2.1⟩
  refine ⟨heuler, heps_all, fun k hk0 ↦ (hnode k hk0).1, fun k hk0 ↦ (hnode k hk0).2,
    fun k π_k xStar_k hint hkl_le ↦ ?_⟩
  have hR_nonneg : 0 ≤ R_ub k := by
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, hfeas.2.2.2.2.2.2.2.2.1]
    · exact (pos_of_mseStationarity_eq_zero hn (hP_pd k) (hlam k).ne' (hPos k) (hnode k hk0).1).le
  exact mse_bound_from_kl_le π_k xStar_k (hP_pd k) (hlam k) (hPos k)
    (heps_all k) (hfeas.2.2.2.2.2.2.2.1 k) hR_nonneg hint hkl_le

/-- Boundary inconsistency at `k = 0` when `R_ub 0 = 0` and `0 < lam 0`: at any fixed point
of Convex Subproblem #2 with `0 < n`, `(P 0).PosDef`, `0 < lam 0`, and
`(1 - (2 * lam 0) • P 0).PosDef`, we have `0 < mseStationarity (P 0) (R_ub 0) (lam 0)` and
hence `nu' 0 ≠ 0`. -/
theorem subproblem2_initial_node_stationarity_pos {n m N : ℕ} [NeZero N]
    (prob : MSEConstrainedCSProblem n m N) (Pbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamBar Rbar : Fin N → ℝ) (eta : ℝ) (P : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) (U : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (lam R_ub eps_ub omega nu nu' : Fin N → ℝ)
    (hfeas : IsFeasibleSubproblem2 prob Pbar lamBar Rbar eta P Y U lam R_ub eps_ub omega nu nu')
    (hfixP : P = Pbar) (hfixLam : lam = lamBar) (hfixR : R_ub = Rbar)
    (hn : 0 < n) (hP0 : (P 0).PosDef) (hlam0 : 0 < lam 0)
    (hPos0 : (1 - (2 * lam 0) • P 0).PosDef) :
    0 < mseStationarity (P 0) (R_ub 0) (lam 0) ∧ nu' 0 ≠ 0 := by
  rcases hfeas with ⟨_, _, _, _, _, _, hstat, _, hR0, _⟩
  refine ⟨by rw [hR0]; exact mseStationarity_pos_of_zero_entropy hn hP0 hlam0.ne' hPos0,
    fun hzero ↦ ?_⟩
  have hk := hstat 0
  rw [← hfixP, ← hfixR, ← hfixLam, hzero, mseStationarityLinearizedEq_self, hR0] at hk
  exact absurd hk (mseStationarity_pos_of_zero_entropy hn hP0 hlam0.ne' hPos0).ne'

/-! ### Section 5: Joint Non-Vacuity Witness on a Double-Integrator System -/

private lemma posDef_two_diag (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [show (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] by
    ext i j; fin_cases i <;> fin_cases j <;> simp]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

/-- Joint intended-domain non-vacuity witness on a 2-state, 1-input, 2-node FOH double-integrator
system: constructs concrete `EntropyConstrainedCSProblem 2 1 2` and
`MSEConstrainedCSProblem 2 1 2` instances together with feasible fixed-point trajectories
satisfying every hypothesis of `subproblem1_fixedPoint_sound`, `subproblem2_node_sound`, and
`subproblem2_fixedPoint_sound` simultaneously. -/
theorem exists_fixedPoint_subproblem1_and_subproblem2_witness :
    ∃ (prob1 : EntropyConstrainedCSProblem 2 1 2) (prob2 : MSEConstrainedCSProblem 2 1 2)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) (lam R_ub eps_ub omega nu nu' : Fin 2 → ℝ),
      prob1.P_init.PosDef ∧ prob1.P_term.PosDef ∧
      (∀ k : Fin 1, (prob1.D k).PosDef) ∧ (∀ k : Fin 1, 0 ≤ prob1.dt k) ∧
      (∀ (k : Fin 1) (i : Fin 2), (prob1.H k i).IsHermitian) ∧
      (∀ k : Fin 2, (P k).PosDef) ∧ (∀ k : Fin 2, 0 < lam k) ∧
      (∀ k : Fin 2, (1 - (2 * lam k) • P k).PosDef) ∧
      IsFeasibleSubproblem1 prob1 P 1 P Y U R_ub omega ∧
      IsFeasibleSubproblem2 prob2 P lam R_ub 1 P Y U lam R_ub eps_ub omega nu nu' ∧
      omega = 0 ∧ nu = 0 ∧ (∀ k : Fin 2, k.val ≠ 0 → nu' k = 0) := by
  let A0 := fohStateMat doubleIntegratorSTM 0 6
  let Bm0 := fohInputMatMinus doubleIntegratorSTM doubleIntegratorB 0 6
  let Bp0 := fohInputMatPlus doubleIntegratorSTM doubleIntegratorB 0 6
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := !![9, 8; 8, 8]
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let P1 : Matrix (Fin 2) (Fin 2) ℝ := !![6, 0; 0, 2]
  let Pterm : Matrix (Fin 2) (Fin 2) ℝ := !![7, 0; 0, 3]
  let K0 : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1 / 3]
  let H0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![P0, P1]
  let U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![K0 * P0, K0 * P1]
  let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![K0 * P0 * K0ᵀ, K0 * P1 * K0ᵀ]
  have hP0_pd : P0.PosDef := posDef_two_diag 1 1 one_pos one_pos
  have hP1_pd : P1.PosDef := posDef_two_diag 6 2 (by norm_num) (by norm_num)
  have hPterm_pd : Pterm.PosDef := posDef_two_diag 7 3 (by norm_num) (by norm_num)
  have hD0_pd : D0.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [D0]) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ D0 *ᵥ x = (3 * x 0 + (8 / 3 : ℝ) * x 1) ^ 2 + (8 / 9 : ℝ) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, D0,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hq]; by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      simpa [hx1] using sq_pos_of_ne_zero (mul_ne_zero three_ne_zero hx0)
    · have h1 := sq_nonneg (3 * x 0 + (8 / 3 : ℝ) * x 1)
      have h2 : 0 < (8 / 9 : ℝ) * x 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1); linarith
  have hH_herm : ∀ i : Fin 2, (H0 i).IsHermitian := fun i ↦ by
    fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [H0]
  have hrate : klRateGaussianClosedForm 1 H0 P0 = 3 / 4 := by
    rw [klRateGaussianClosedForm_def, Fin.sum_univ_two]
    simp only [H0, P0, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; norm_num
  obtain ⟨lam1, ⟨⟨hlam1_pos, hlam1_posDef⟩, _⟩, _⟩ :=
    existsUnique_mseUpperBound_minimizer (n := 2) (by norm_num) hP1_pd (R := 9 / 2) (by norm_num)
  have hstat1 : mseStationarity P1 (9 / 2) lam1 = 0 := by
    obtain ⟨lamMax, _, hset, hderiv, _⟩ :=
      strictMonoOn_mseUpperBound_deriv (n := 2) (by norm_num) hP1_pd (R := 9 / 2) (by norm_num)
    have hmem : lam1 ∈ Set.Ioo 0 lamMax := hset ▸ ⟨hlam1_pos, hlam1_posDef⟩
    have hmin' : IsMinOn (mseUpperBound P1 (9 / 2)) (Set.Ioo 0 lamMax) lam1 := by rwa [← hset]
    have hd := (hmin'.isLocalMin (isOpen_Ioo.mem_nhds hmem)).deriv_eq_zero
    rw [(hderiv lam1 hmem).deriv] at hd
    exact (mseUpperBoundDerivLam_eq_zero_iff P1 (9 / 2) hlam1_pos.ne').1 hd
  let lam : Fin 2 → ℝ := ![1 / 4, lam1]; let R_ub : Fin 2 → ℝ := ![0, 9 / 2]
  let eps_ub : Fin 2 → ℝ := ![mseUpperBound P0 0 (1 / 4), mseUpperBound P1 (9 / 2) lam1]
  let omega : Fin 2 → ℝ := 0; let nu : Fin 2 → ℝ := 0
  let nu' : Fin 2 → ℝ := ![-mseStationarity P0 0 (1 / 4), 0]
  let prob1 : EntropyConstrainedCSProblem 2 1 2 :=
    { A := fun _ ↦ A0, B_minus := fun _ ↦ Bm0, B_plus := fun _ ↦ Bp0, D := fun _ ↦ D0,
      dt := fun _ ↦ 6, P_init := P0, P_term := Pterm, σ := 1, H := fun _ ↦ H0, R_ub_max := 5 }
  let prob2 : MSEConstrainedCSProblem 2 1 2 :=
    { A := fun _ ↦ A0, B_minus := fun _ ↦ Bm0, B_plus := fun _ ↦ Bp0, D := fun _ ↦ D0,
      dt := fun _ ↦ 6, P_init := P0, σ := 1, H := fun _ ↦ H0,
      mseMax := max (eps_ub 0) (eps_ub 1) + 1 }
  have hdyn : ∀ k : Fin 1, P ⟨k.val + 1, by omega⟩ =
      fohCovStep (prob1.A k) (prob1.B_minus k) (prob1.B_plus k) (prob1.D k)
        (P ⟨k.val, by omega⟩) (U ⟨k.val, by omega⟩) (Y ⟨k.val, by omega⟩)
        (U ⟨k.val + 1, by omega⟩) (Y ⟨k.val + 1, by omega⟩) := fun k ↦ by
    fin_cases k
    refine foh_covariance_evolution_algebraic A0 Bm0 Bp0 D0 P0 P1 K0 K0
      (K0 * P0) (K0 * P0 * K0ᵀ) (K0 * P1) (K0 * P1 * K0ᵀ)
      hP0_pd.isHermitian.eq.symm hP1_pd.isHermitian.eq.symm rfl rfl rfl rfl ?_
    simp only [A0, Bm0, Bp0, doubleIntegrator_fohStateMat,
      doubleIntegrator_fohInputMatMinus, doubleIntegrator_fohInputMatPlus]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D0, P0, P1, K0, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap,
        Fin.sum_univ_two] <;> norm_num
  have hlmi : ∀ k : Fin 2, (schurLMI (P k) (U k) (Y k)).PosSemidef := fun k ↦ by
    fin_cases k
    · exact posSemidef_schurLMI_of_feedback K0 _ _ hP0_pd rfl rfl
    · exact posSemidef_schurLMI_of_feedback K0 _ _ hP1_pd rfl rfl
  have hterm_eq : Pterm - P ⟨2 - 1, by norm_num⟩ = !![1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pterm, P, P1] <;> norm_num
  have hterm : (Pterm - P ⟨2 - 1, by norm_num⟩).PosSemidef :=
    hterm_eq ▸ (posDef_two_diag 1 1 one_pos one_pos).posSemidef
  have hP_pd : ∀ k : Fin 2, (P k).PosDef := fun k ↦ by fin_cases k <;> [exact hP0_pd; exact hP1_pd]
  have hPos0_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * (1 / 4 : ℝ)) • P0 =
      !![1 / 2, 0; 0, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0] <;> norm_num
  have hPos0 : (1 - (2 * (1 / 4 : ℝ)) • P0).PosDef :=
    hPos0_eq ▸ posDef_two_diag (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hkl_step : ∀ k : Fin 1, R_ub ⟨k.val + 1, by omega⟩ =
      klRateLinearizedStep 1 H0 6 (R_ub ⟨k.val, by omega⟩) (omega ⟨k.val, by omega⟩)
        (P ⟨k.val, by omega⟩) (P ⟨k.val, by omega⟩) := fun k ↦ by
    fin_cases k; change (9 / 2 : ℝ) = klRateLinearizedStep 1 H0 6 0 0 P0 P0
    rw [klRateLinearizedStep_self, hrate]; norm_num
  have hfeas1 : IsFeasibleSubproblem1 prob1 P 1 P Y U R_ub omega :=
    ⟨⟨hdyn, hlmi, rfl, hterm, fun k ↦ (hP_pd k).posSemidef⟩, hkl_step, rfl,
      by change (9 / 2 : ℝ) ≤ 5; norm_num,
      fun k ↦ by simp only [sub_self, frobNorm_zero]; exact zero_le_one⟩
  have hfeas2 : IsFeasibleSubproblem2 prob2 P lam R_ub 1 P Y U lam R_ub eps_ub omega nu nu' := by
    refine ⟨hdyn, hlmi, rfl, fun k ↦ (hP_pd k).posSemidef, hkl_step,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, rfl, fun k ↦ ?_⟩
    · fin_cases k <;> rw [show nu _ = 0 from rfl, mseLinearizedEq_self] <;> rfl
    · fin_cases k
      · change mseStationarityLinearizedEq P0 0 (1 / 4) P0 0 (1 / 4) (-mseStationarity P0 0 (1 / 4))
        rw [mseStationarityLinearizedEq_def]; simp
      · change mseStationarityLinearizedEq P1 (9 / 2) lam1 P1 (9 / 2) lam1 0
        rw [mseStationarityLinearizedEq_self]; exact hstat1
    · fin_cases k <;> dsimp [prob2] <;> [exact (le_max_left _ _).trans (by linarith);
        exact (le_max_right _ _).trans (by linarith)]
    · simp only [sub_self, frobNorm_zero, abs_zero, add_zero]; exact zero_le_one
  refine ⟨prob1, prob2, P, Y, U, lam, R_ub, eps_ub, omega, nu, nu',
    hP0_pd, hPterm_pd, fun _ ↦ hD0_pd, fun _ ↦ by norm_num, fun _ ↦ hH_herm,
    hP_pd, fun k ↦ ?_, fun k ↦ ?_, hfeas1, hfeas2, rfl, rfl, fun k hk ↦ ?_⟩
  · fin_cases k <;> dsimp [lam] <;> [norm_num; exact hlam1_pos]
  · fin_cases k <;> dsimp [lam] <;> [exact hPos0; exact hlam1_posDef]
  · fin_cases k <;> [exact absurd rfl hk; rfl]

end Papers.arxiv_2607_16914
