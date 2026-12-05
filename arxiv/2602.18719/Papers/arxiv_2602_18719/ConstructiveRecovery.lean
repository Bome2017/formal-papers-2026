module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.ChristoffelSampling
public import Papers.arxiv_2602_18719.NormDiscretization
public import Papers.arxiv_2602_18719.RKHSPreliminaries

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Constructive Sampling Recovery, Subsampling, Runtime Dominance, and Fast Updates

This module formalizes Algorithm 1 (`\label{alg:abstract-construction}`), candidate-set
subsampling, negative-binomial / shifted-geometric runtime dominance (Lemma 22,
`\label{lem:accept_proba}`, and Corollary 25), and the rank-one Woodbury matrix updates and
computational complexity bounds of Section 5.3 (`\label{subsec:fast-comp}`) of
`arXiv:2602.18719v1` (`arXiv:2602.18719`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.18719».algLowerInit`, `Papers.«arxiv-2602.18719».algLowerMat`,
  `Papers.«arxiv-2602.18719».algUpperInit`, `Papers.«arxiv-2602.18719».algUpperOp`,
  `Papers.«arxiv-2602.18719».algAcceptancePred`, and `Papers.«arxiv-2602.18719».algStepWeight`:
  the barrier matrices/operators, acceptance predicate $\Delta(x) \ge 0$, and step weights of
  Algorithm 1 (`CDKU.tex`, lines 1164–1204).
- `Papers.«arxiv-2602.18719».subsampling_greedy_search` and
  `Papers.«arxiv-2602.18719».subsampling_of_discrete_frame`: deterministic greedy subsampling
  from a discrete frame (`CDKU.tex`, Remark 26, lines 1310–1332).
- `Papers.«arxiv-2602.18719».shiftedGeometricMeasure`,
  `Papers.«arxiv-2602.18719».sequentialStageTrialCount`,
  `Papers.«arxiv-2602.18719».sequentialStageTrialCount_expectation_and_shiftedGeometric_tail`, and
  `Papers.«arxiv-2602.18719».christoffel_two_mul_acceptance_and_budget_bounds`: negative-binomial
  runtime dominance and expected $O((c + N n) n^2)$ budget for $n = 2m$ (`CDKU.tex`, lines
  1244–1308).
- `Papers.«arxiv-2602.18719».matrix_woodbury_sub`,
  `Papers.«arxiv-2602.18719».trace_mul_woodbury_sub`, and
  `Papers.«arxiv-2602.18719».woodbury_sub_mulVec`: rank-one Woodbury identities for
  $W = (D - M M^*)^{-1}$ (`CDKU.tex`, Section 5.3, lines 1571–1620).

## Source correspondence

- Section 5.1 (`CDKU.tex`, Algorithm 1 (`\label{alg:abstract-construction}`), Lemma 22
  (`\label{lem:accept_proba}`), Corollary 25, and Remark 26, lines 1160–1335):
  `algLowerInit`, `algLowerMat`, `algUpperInit`, `algUpperOp`, `algAcceptancePred`,
  `algStepWeight`, `subsampling_greedy_search`, `subsampling_of_discrete_frame`,
  `shiftedGeometricMeasure`, `sequentialStageTrialCount`,
  `sequentialStageTrialCount_expectation_and_shiftedGeometric_tail`,
  `christoffel_two_mul_acceptance_and_budget_bounds`.
- Section 5.3 (`CDKU.tex`, `\label{subsec:fast-comp}`, lines 1571–1620):
  `matrix_woodbury_sub`, `trace_mul_woodbury_sub`, `woodbury_sub_mulVec`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function Matrix MeasureTheory Metric InnerProductSpace ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal Matrix MatrixOrder
  InnerProductSpace lp Topology

/-! ### Algorithm 1 Step Predicate and Candidate-Set Subsampling -/

section AlgorithmOne

/-- Initial lower barrier matrix `A_0 = (δ m / r) I` in Algorithm 1 (`CDKU.tex`, line 1166). -/
noncomputable def algLowerInit {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) : Matrix ι ι ℂ :=
  let m : ℝ := Fintype.card ι
  let r : ℝ := √((m - 1) / (n : ℝ))
  let δ : ℝ := (1 - r) / (n : ℝ)
  ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Unfolding lemma for `algLowerInit`. -/
theorem algLowerInit_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    algLowerInit (ι := ι) n =
      let m : ℝ := Fintype.card ι
      let r : ℝ := √((m - 1) / (n : ℝ))
      let δ : ℝ := (1 - r) / (n : ℝ)
      ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rfl

/-- Stage-`k` lower barrier matrix `A_k = A_0 - k δ_ε I + ∑_{i < k} w_i a(x_i) a(x_i)^*` in
Algorithm 1 under modified increment `δ_ε = (1 - r - ε) / n`. -/
noncomputable def algLowerMat {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) : Matrix ι ι ℂ :=
  let m : ℝ := Fintype.card ι
  let r : ℝ := √((m - 1) / (n : ℝ))
  let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  algLowerInit n - ((k : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w

/-- Unfolding lemma for `algLowerMat`. -/
theorem algLowerMat_def {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) :
    algLowerMat a n ε x w =
      let m : ℝ := Fintype.card ι
      let r : ℝ := √((m - 1) / (n : ℝ))
      let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
      algLowerInit n - ((k : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w := by
  rfl

/-- Initial upper barrier operator `B_0 = (ζ Tr(J) / s) id` in Algorithm 1 (`CDKU.tex`,
line 1166). -/
noncomputable def algUpperInit {D 𝕀 : Type*} [MeasurableSpace D]
    (μ : Measure D) (b : 𝕀 → D → ℂ) (n : ℕ) : Ell2 𝕀 →L[ℂ] Ell2 𝕀 :=
  let J := gramOperator μ b
  let T : ℝ := realTrace J
  let M : ℝ := T / opMaxEigenvalue J
  let s : ℝ := √((M - 1) / (n : ℝ))
  let ζ : ℝ := (1 + s) / (n : ℝ)
  ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)

/-- Unfolding lemma for `algUpperInit`. -/
theorem algUpperInit_def {D 𝕀 : Type*} [MeasurableSpace D]
    (μ : Measure D) (b : 𝕀 → D → ℂ) (n : ℕ) :
    algUpperInit μ b n =
      ((((1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) / (n : ℝ)))
          / (n : ℝ)) * realTrace (gramOperator μ b) /
        √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) / (n : ℝ)) : ℝ) :
        ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) := by rfl

/-- Stage-`k` upper barrier operator `B_k = B_0 + k ζ J - ∑_{i < k} w_i b(x_i) b(x_i)^*` in
Algorithm 1. -/
noncomputable def algUpperOp {D 𝕀 : Type*} [MeasurableSpace D]
    (μ : Measure D) (b : 𝕀 → D → ℂ) (n : ℕ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) :
    Ell2 𝕀 →L[ℂ] Ell2 𝕀 :=
  algUpperInit μ b n +
    ((k : ℝ) * (((1 + √((realTrace (gramOperator μ b) /
      opMaxEigenvalue (gramOperator μ b) - 1) / (n : ℝ))) / (n : ℝ) : ℝ) : ℂ)) • gramOperator μ b -
    discreteGramOperator b x w

/-- Unfolding lemma for `algUpperOp`. -/
theorem algUpperOp_def {D 𝕀 : Type*} [MeasurableSpace D]
    (μ : Measure D) (b : 𝕀 → D → ℂ) (n : ℕ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) :
    algUpperOp μ b n x w =
      algUpperInit μ b n +
        ((k : ℝ) * (((1 + √((realTrace (gramOperator μ b) /
          opMaxEigenvalue (gramOperator μ b) - 1) / (n : ℝ))) / (n : ℝ) : ℝ) : ℂ)) •
          gramOperator μ b - discreteGramOperator b x w := by rfl

/-- Algorithm 1 step-wise acceptance predicate (`CDKU.tex`, Algorithm 1, line 5) at stage `k`
with shifted lower increment `δ_ε = (1 - r - ε) / n` and already-selected points `x : Fin k → D`
and weights `w : Fin k → ℝ`. -/
def algAcceptancePred {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [DecidableEq ι] (μ : Measure D) (a : ι → D → ℂ)
    (b : 𝕀 → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) (y : D) : Prop :=
  let m : ℝ := Fintype.card ι
  let r : ℝ := √((m - 1) / (n : ℝ))
  let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  let J := gramOperator μ b
  let T : ℝ := realTrace J
  let M : ℝ := T / opMaxEigenvalue J
  let s : ℝ := √((M - 1) / (n : ℝ))
  let ζ : ℝ := (1 + s) / (n : ℝ)
  let U := if 1 + 1 / (n : ℝ) ≤ M then
      upperVerifier J (algUpperOp μ b n x w) ζ (evalEll2 b y)
    else ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2
  Memℓp (fun j ↦ b j y) 2 ∧
    0 < lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y) ∧
    U ≤ lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y)

/-- Unfolding lemma for `algAcceptancePred`. -/
theorem algAcceptancePred_def {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [DecidableEq ι] (μ : Measure D) (a : ι → D → ℂ)
    (b : 𝕀 → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) (y : D) :
    algAcceptancePred μ a b n ε x w y ↔
      let m : ℝ := Fintype.card ι
      let r : ℝ := √((m - 1) / (n : ℝ))
      let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
      let J := gramOperator μ b
      let T : ℝ := realTrace J
      let M : ℝ := T / opMaxEigenvalue J
      let s : ℝ := √((M - 1) / (n : ℝ))
      let ζ : ℝ := (1 + s) / (n : ℝ)
      let U := if 1 + 1 / (n : ℝ) ≤ M then
          upperVerifier J (algUpperOp μ b n x w) ζ (evalEll2 b y)
        else ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2
      Memℓp (fun j ↦ b j y) 2 ∧
        0 < lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y) ∧
        U ≤ lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y) := by
  rfl

/-- Canonical positive weight `w_new = (L_{A_k}^{δ_ε}(a(y)))⁻¹` assigned in Algorithm 1 line 6 upon
accepting candidate `y`. -/
noncomputable def algStepWeight {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) (y : D) : ℝ :=
  let m : ℝ := Fintype.card ι
  let r : ℝ := √((m - 1) / (n : ℝ))
  let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  (lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y))⁻¹

/-- Unfolding lemma for `algStepWeight`. -/
theorem algStepWeight_def {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) (y : D) :
    algStepWeight a n ε x w y =
      let m : ℝ := Fintype.card ι
      let r : ℝ := √((m - 1) / (n : ℝ))
      let δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
      (lowerVerifier (algLowerMat a n ε x w) δ_ε (fun j ↦ a j y))⁻¹ := by
  rfl

/-- Valid `k`-step barrier state invariant for Algorithm 1 under modified lower increment
`δ_ε = (1 - r - ε) / n`. -/
def AlgValidState {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [DecidableEq ι] (μ : Measure D) (a : ι → D → ℂ)
    (b : 𝕀 → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) : Prop :=
  let m : ℝ := Fintype.card ι
  let r : ℝ := √((m - 1) / (n : ℝ))
  let δ : ℝ := (1 - r) / (n : ℝ)
  let J := gramOperator μ b
  let T : ℝ := realTrace J
  let M : ℝ := T / opMaxEigenvalue J
  let s : ℝ := √((M - 1) / (n : ℝ))
  let ζ : ℝ := (1 + s) / (n : ℝ)
  (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧
    (algLowerMat a n ε x w).PosDef ∧ lowerPotential (algLowerMat a n ε x w) ≤ r / δ ∧
    if 1 + 1 / (n : ℝ) ≤ M then
      IsCoercivePos (algUpperOp μ b n x w) ∧ upperPotential J (algUpperOp μ b n x w) ≤ s / ζ
    else ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ)

/-- Unfolding lemma for `AlgValidState`. -/
theorem algValidState_def {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [DecidableEq ι] (μ : Measure D) (a : ι → D → ℂ)
    (b : 𝕀 → D → ℂ) (n : ℕ) (ε : ℝ) {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) :
    AlgValidState μ a b n ε x w ↔
      let m : ℝ := Fintype.card ι
      let r : ℝ := √((m - 1) / (n : ℝ))
      let δ : ℝ := (1 - r) / (n : ℝ)
      let J := gramOperator μ b
      let T : ℝ := realTrace J
      let M : ℝ := T / opMaxEigenvalue J
      let s : ℝ := √((M - 1) / (n : ℝ))
      let ζ : ℝ := (1 + s) / (n : ℝ)
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧
        (algLowerMat a n ε x w).PosDef ∧ lowerPotential (algLowerMat a n ε x w) ≤ r / δ ∧
        if 1 + 1 / (n : ℝ) ≤ M then
          IsCoercivePos (algUpperOp μ b n x w) ∧ upperPotential J (algUpperOp μ b n x w) ≤ s / ζ
        else ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ) := by
  rfl

private lemma nontrivial_ell2_alg (𝕀 : Type*) [Nonempty 𝕀] : Nontrivial (Ell2 𝕀) := by
  classical
  let k₀ : 𝕀 := Classical.arbitrary 𝕀
  refine ⟨ell2Basis 𝕀 k₀, 0, fun h ↦ (one_ne_zero (α := ℂ)) ?_⟩
  have h1 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, (ell2Basis 𝕀).orthonormal.1 k₀]; simp
  have h2 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = 0 := by nth_rw 1 [h]; rw [inner_zero_left]
  exact h1.symm.trans h2

private lemma lt_inv_lowerPotential_alg {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {r δ : ℝ} (hr1 : r < 1) (hδ : 0 < δ)
    (hΦ : lowerPotential A ≤ r / δ) : δ < (lowerPotential A)⁻¹ := by
  have hΦ_pos : 0 < lowerPotential A := lowerPotential_pos hA
  have hmul : lowerPotential A * δ < 1 := ((le_div_iff₀ hδ).mp hΦ).trans_lt hr1
  have h1 : lowerPotential A < 1 / δ := (lt_div_iff₀ hδ).mpr hmul
  rw [one_div] at h1
  exact (lt_inv_comm₀ hδ hΦ_pos).mpr h1

private lemma alg_A0_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    let m : ℝ := Fintype.card ι
    let r : ℝ := √((m - 1) / (n : ℝ))
    let δ : ℝ := (1 - r) / (n : ℝ)
    0 < r ∧ r < 1 ∧ 0 < δ ∧ (algLowerInit (ι := ι) n).PosDef ∧
      lowerPotential (algLowerInit (ι := ι) n) = r / δ := by
  intro m r δ
  have hm_gt1 : (1 : ℝ) < m := by
    change (1 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hm.trans hn))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hm_gt1) hn_pos)
  have hr_lt1 : r < 1 := by
    have hm_le : m ≤ (n : ℝ) := by change (Fintype.card ι : ℝ) ≤ (n : ℝ); exact_mod_cast hn
    exact (Real.sqrt_lt' one_pos).mpr (by rw [one_pow, div_lt_one hn_pos]; linarith)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_lt1) hn_pos
  have hc_pos : 0 < δ * m / r := div_pos (mul_pos hδ_pos (by linarith)) hr_pos
  have hA₀_pos : (algLowerInit (ι := ι) n).PosDef := by
    rw [algLowerInit_def]
    exact Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hc_pos)
  have hA₀_inv : (algLowerInit (ι := ι) n)⁻¹ =
      (((δ * m / r : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [algLowerInit_def]
    dsimp only
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
  have hΦ : lowerPotential (algLowerInit (ι := ι) n) = r / δ := by
    rw [lowerPotential_def, hA₀_inv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : ((Fintype.card ι : ℕ) : ℂ) = (m : ℂ) := by norm_cast
    change ((((δ * m / r : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card ι : ℕ) : ℂ)).re = r / δ
    rw [hcard, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hm0 : m ≠ 0 := by linarith
    field_simp [hδ_pos.ne', hr_pos.ne', hm0]
  exact ⟨hr_pos, hr_lt1, hδ_pos, hA₀_pos, hΦ⟩

private lemma alg_B0_spec {D 𝕀 : Type*} [MeasurableSpace D] [Nonempty 𝕀]
    {μ : Measure D} {b : 𝕀 → D → ℂ} (hJ : IsTraceClassPosDef (gramOperator μ b))
    {n : ℕ} (hn : 1 ≤ n)
    (hM_ge : 1 + 1 / (n : ℝ) ≤ realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b)) :
    let J := gramOperator μ b
    let T : ℝ := realTrace J
    let M : ℝ := T / opMaxEigenvalue J
    let s : ℝ := √((M - 1) / (n : ℝ))
    let ζ : ℝ := (1 + s) / (n : ℝ)
    (n : ℝ)⁻¹ ≤ s ∧ 0 < s ∧ 0 < ζ ∧ IsCoercivePos (algUpperInit μ b n) ∧
      upperPotential J (algUpperInit μ b n) = s / ζ := by
  intro J T M s ζ
  have := nontrivial_ell2_alg 𝕀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hT_pos : 0 < T := by
    have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
    have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
    change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
    simpa [T] using h1
  have hs_ge : (n : ℝ)⁻¹ ≤ s := by
    rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
    refine Real.sqrt_le_sqrt ?_; rw [sq, div_eq_mul_inv]
    have h1 : (n : ℝ)⁻¹ ≤ M - 1 := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
    exact mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hn_pos).le
  have hs_pos : 0 < s := (inv_pos.mpr hn_pos).trans_le hs_ge
  have hζ_pos : 0 < ζ := div_pos (by linarith) hn_pos
  have hc_pos : 0 < ζ * T / s := div_pos (mul_pos hζ_pos hT_pos) hs_pos
  have hSA : IsSelfAdjoint (algUpperInit μ b n) := by
    rw [algUpperInit_def]
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))
  have hcoerc : IsCoercivePos (algUpperInit μ b n) := by
    rw [isCoercivePos_def]
    refine ⟨hSA, ζ * T / s, hc_pos, fun v ↦ ?_⟩
    rw [algUpperInit_def]
    change (ζ * T / s) * ‖v‖ ^ 2 ≤ (⟪v, ((ζ * T / s : ℝ) : ℂ) • v⟫_ℂ).re
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    simp [← Complex.ofReal_pow]
  have hopInv : opInv (algUpperInit μ b n) =
      (((ζ * T / s : ℝ)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) := by
    let idE : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ContinuousLinearMap.id ℂ (Ell2 𝕀)
    have h1 : algUpperInit μ b n ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) = idE := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [algUpperInit_def]
      change ((ζ * T / s : ℝ) : ℂ) • ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • v) = v
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
    calc opInv (algUpperInit μ b n)
        = opInv (algUpperInit μ b n) ∘L
            (algUpperInit μ b n ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE)) := by
            rw [h1, ContinuousLinearMap.comp_id]
      _ = (opInv (algUpperInit μ b n) ∘L algUpperInit μ b n) ∘L
            ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE := by
            rw [opInv_comp hcoerc, ContinuousLinearMap.id_comp]
  have hΨ : upperPotential J (algUpperInit μ b n) = s / ζ := by
    rw [upperPotential_def, hopInv]
    have hcomp : J ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)) =
        (((ζ * T / s)⁻¹ : ℝ) : ℂ) • J := ContinuousLinearMap.ext fun v ↦ by simp
    rw [hcomp, realTrace_real_smul]
    change (ζ * T / s)⁻¹ * T = s / ζ; field_simp [hζ_pos.ne', hs_pos.ne', hT_pos.ne']
  exact ⟨hs_ge, hs_pos, hζ_pos, hcoerc, hΨ⟩

private lemma algValidState_zero {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [DecidableEq ι] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ}
    {b : 𝕀 → D → ℂ} (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) (ε : ℝ) :
    AlgValidState μ a b n ε (Fin.elim0 : Fin 0 → D) (Fin.elim0 : Fin 0 → ℝ) := by
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  obtain ⟨-, -, -, hA₀, hΦ₀⟩ := alg_A0_spec (ι := ι) hm hn
  rw [algValidState_def]
  have hL0 : algLowerMat a n ε (Fin.elim0 : Fin 0 → D) (Fin.elim0 : Fin 0 → ℝ) =
      algLowerInit n := by
    simp [algLowerMat_def, discreteGramMatrix_def]
  have hU0 : algUpperOp μ b n (Fin.elim0 : Fin 0 → D) (Fin.elim0 : Fin 0 → ℝ) =
      algUpperInit μ b n := by
    rw [algUpperOp_def]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [discreteGramOperator_def]
  refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, hL0 ▸ hA₀, hL0 ▸ hΦ₀.le, ?_⟩
  split_ifs with hM
  · obtain ⟨-, -, -, hB₀, hΨ₀⟩ := alg_B0_spec hJ hn1 hM
    exact ⟨hU0 ▸ hB₀, hU0 ▸ hΨ₀.le⟩
  · exact fun i ↦ i.elim0

private lemma algValidState_snoc {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ}
    {b : 𝕀 → D → ℂ} (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (_hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2)
    {k : ℕ} {x : Fin k → D} {w : Fin k → ℝ} (hvalid : AlgValidState μ a b n ε x w)
    {y : D} (hacc : algAcceptancePred μ a b n ε x w y) :
    AlgValidState μ a b n ε (Fin.snoc x y) (Fin.snoc w (algStepWeight a n ε x w y)) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := √((m - 1) / (n : ℝ))
  set δ : ℝ := (1 - r) / (n : ℝ)
  set δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  set J := gramOperator μ b
  set T : ℝ := realTrace J
  set M : ℝ := T / opMaxEigenvalue J
  set s : ℝ := √((M - 1) / (n : ℝ))
  set ζ : ℝ := (1 + s) / (n : ℝ)
  set Ak := algLowerMat a n ε x w
  set Bk := algUpperOp μ b n x w
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hr_pos, hr_lt1, hδ_pos, -, -⟩ := alg_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hr_lt1' : r < 1 := hr_lt1
  have hδ_pos' : 0 < δ := hδ_pos
  have hsq_le : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
  have hδε_pos : 0 < δ_ε := div_pos (by linarith) hn_pos
  have hδε_lt_δ : δ_ε < δ := (div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)
  rw [algValidState_def] at hvalid ⊢
  rw [algAcceptancePred_def] at hacc
  obtain ⟨hw, hmem, hAk_pos, hΦAk, hUp⟩ := hvalid
  obtain ⟨hy_mem, hy_L_pos, hy_UL⟩ := hacc
  have hw_new_eq : algStepWeight a n ε x w y = (lowerVerifier Ak δ_ε (fun j ↦ a j y))⁻¹ := by
    rw [algStepWeight_def]
  set w_new : ℝ := algStepWeight a n ε x w y
  have hw_new_pos : 0 < w_new := hw_new_eq ▸ inv_pos.mpr hy_L_pos
  have hw_inv_eq : w_new⁻¹ = lowerVerifier Ak δ_ε (fun j ↦ a j y) := by
    rw [hw_new_eq, inv_inv]
  have hΦAk_ε : lowerPotential Ak ≤ r / δ_ε :=
    hΦAk.trans ((div_le_div_iff_of_pos_left hr_pos' hδ_pos' hδε_pos).mpr hδε_lt_δ.le)
  have hδε_ub : δ_ε < (lowerPotential Ak)⁻¹ :=
    lt_inv_lowerPotential_alg hAk_pos hr_lt1' hδε_pos hΦAk_ε
  have hL_snoc : algLowerMat a n ε (Fin.snoc x y) (Fin.snoc w w_new) =
      Ak - (δ_ε : ℂ) • (1 : Matrix ι ι ℂ) + (w_new : ℂ) • outerMatrix (fun j ↦ a j y) := by
    have hdisc : discreteGramMatrix a (Fin.snoc x y) (Fin.snoc w w_new) =
        discreteGramMatrix a x w + (w_new : ℂ) • outerMatrix (fun j ↦ a j y) := by
      rw [discreteGramMatrix_def, Fin.sum_univ_castSucc]; simp [discreteGramMatrix_def]
    dsimp only [Ak, δ_ε, r, m]; rw [algLowerMat_def, algLowerMat_def, hdisc]
    ext j₁ j₂; simp [add_mul, add_smul, sub_eq_add_neg]; ring
  have hU_snoc : algUpperOp μ b n (Fin.snoc x y) (Fin.snoc w w_new) =
      Bk + (ζ : ℂ) • J -
        (w_new : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b y) (evalEll2 b y) := by
    have hdisc : discreteGramOperator b (Fin.snoc x y) (Fin.snoc w w_new) =
        discreteGramOperator b x w +
          (w_new : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b y) (evalEll2 b y) := by
      rw [discreteGramOperator_def, Fin.sum_univ_castSucc]; simp [discreteGramOperator_def]
    dsimp only [Bk, ζ, s, M, T, J]; rw [algUpperOp_def, algUpperOp_def, hdisc]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, Nat.cast_add, Nat.cast_one, Complex.ofReal_add]
    module
  obtain ⟨hA_upd, hΦ_upd⟩ :=
    lowerPotential_rankOne_update hAk_pos hw_new_pos hδε_pos hδε_ub hw_inv_eq.le
  refine ⟨fun i ↦ Fin.lastCases (by simpa using hw_new_pos) (fun j ↦ by simpa using hw j) i,
    fun i ↦ Fin.lastCases (by simpa using hy_mem) (fun j ↦ by simpa using hmem j) i,
    hL_snoc ▸ hA_upd, hL_snoc ▸ hΦ_upd.trans hΦAk, ?_⟩
  split_ifs with hM_ge
  · obtain ⟨-, -, hζ_pos, -, -⟩ := alg_B0_spec hJ hn1 hM_ge
    have hζ_pos' : 0 < ζ := hζ_pos
    have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
      simpa only [Bk, J, s, ζ, M, T, hM_ge, ↓reduceIte] using hUp
    have hU_bound : upperVerifier J Bk ζ (evalEll2 b y) ≤ w_new⁻¹ := by
      rw [hw_inv_eq]; simpa only [Ak, Bk, J, ζ, s, M, T, δ_ε, r, m, hM_ge, ↓reduceIte] using hy_UL
    obtain ⟨hB_upd, -, hΨ_upd⟩ :=
      upperPotential_rankOne_update hJ hUp'.1 hw_new_pos hζ_pos' hU_bound
    exact ⟨hU_snoc ▸ hB_upd, hU_snoc ▸ hΨ_upd.trans hUp'.2⟩
  · have hUp' : ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / (n : ℝ) := by
      simpa only [M, T, J, hM_ge, ↓reduceIte] using hUp
    have := nontrivial_ell2_alg 𝕀
    have hT_pos : 0 < T := by
      have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
      have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
      change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
      simpa [T] using h1
    intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa using hUp' j) i
    simp only [Fin.snoc_last]
    have hU_bound : ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2 ≤ w_new⁻¹ := by
      rw [hw_inv_eq]; simpa only [Ak, M, T, J, δ_ε, r, m, hM_ge, ↓reduceIte] using hy_UL
    have hmul := mul_le_mul_of_nonneg_left hU_bound hw_new_pos.le
    rw [mul_inv_cancel₀ hw_new_pos.ne'] at hmul; rw [le_div_iff₀ hn_pos]
    have hmul2 := mul_le_mul_of_nonneg_right hmul hT_pos.le
    have hsimp : w_new * (((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2) * T =
        w_new * ‖evalEll2 b y‖ ^ 2 * n := by field_simp [hT_pos.ne']
    linarith

private lemma algValidState_accept_prob_ge {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2)
    {k : ℕ} {x : Fin k → D} {w : Fin k → ℝ} (hvalid : AlgValidState μ a b n ε x w) :
    ε / (Fintype.card ι : ℝ) ≤
      (christoffelMeasure μ a).real {y : D | algAcceptancePred μ a b n ε x w y} := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := √((m - 1) / (n : ℝ))
  set δ : ℝ := (1 - r) / (n : ℝ)
  set J := gramOperator μ b
  set T : ℝ := realTrace J
  set M : ℝ := T / opMaxEigenvalue J
  set s : ℝ := √((M - 1) / (n : ℝ))
  set ζ : ℝ := (1 + s) / (n : ℝ)
  set Ak := algLowerMat a n ε x w
  set Bk := algUpperOp μ b n x w
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hr_pos, hr_lt1, -, -, hΦ₀⟩ := alg_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hr_lt1' : r < 1 := hr_lt1
  have hΦ₀' : lowerPotential (algLowerInit (ι := ι) n) = r / δ := hΦ₀
  have hsq_le : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
  have hrε : r + ε < 1 := by linarith
  have _ : IsProbabilityMeasure (christoffelMeasure μ a) :=
    isProbabilityMeasure_christoffelMeasure ha hI
  rw [algValidState_def] at hvalid
  obtain ⟨-, -, hAk_pos, hΦAk, hUp⟩ := hvalid
  by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
  · obtain ⟨-, hs_pos, hζ_pos, -, hΨ₀⟩ := alg_B0_spec hJ hn1 hM_ge
    have hs_pos' : 0 < s := hs_pos
    have hζ_pos' : 0 < ζ := hζ_pos
    have hΨ₀' : upperPotential J (algUpperInit μ b n) = s / ζ := hΨ₀
    have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
      simpa only [Bk, J, s, ζ, M, T, hM_ge, ↓reduceIte] using hUp
    have hgap_B₀ : ζ⁻¹ + upperPotential J (algUpperInit μ b n) = (n : ℝ) := by
      rw [hΨ₀']; have h1s : 1 + s ≠ 0 := by linarith
      dsimp [ζ]; field_simp [h1s, hn_pos.ne']
    have hgap_A₀ : δ⁻¹ - lowerPotential (algLowerInit (ι := ι) n) = (n : ℝ) := by
      rw [hΦ₀']; have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1').ne'
      dsimp [δ]; field_simp [h1r, hn_pos.ne']
    have hgap_k : ζ⁻¹ + upperPotential J Bk ≤ δ⁻¹ - lowerPotential Ak := by
      linarith [hΦAk, hUp'.2, hΦ₀', hΨ₀']
    have hprob := (christoffel_accept_prob_ge ha hI hb hsum hJ hAk_pos hUp'.1 hn1 hε_pos hrε
      hζ_pos' hΦAk hgap_k).1
    refine hprob.trans (measureReal_mono fun y hy ↦ ?_)
    change algAcceptancePred μ a b n ε x w y
    rw [algAcceptancePred_def]
    simpa only [Set.mem_ofPred_eq, Ak, Bk, J, ζ, s, M, T, r, m, hM_ge, ↓reduceIte] using hy
  · have hprob := (christoffel_accept_prob_scalar_ge ha hI hb hsum hJ hAk_pos hn1 hε_pos hrε
      hΦAk).1
    refine hprob.trans (measureReal_mono fun y hy ↦ ?_)
    change algAcceptancePred μ a b n ε x w y
    rw [algAcceptancePred_def]
    simpa only [Set.mem_ofPred_eq, Ak, M, T, J, r, m, hM_ge, ↓reduceIte] using hy

private lemma algValidState_final_bounds {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (hJ : IsTraceClassPosDef (gramOperator μ b))
    (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ}
    (_hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2)
    {x : Fin n → D} {w : Fin n → ℝ} (hvalid : AlgValidState μ a b n ε x w) :
    (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
          (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  have := nontrivial_ell2_alg 𝕀
  set m : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := √((m - 1) / (n : ℝ))
  set δ : ℝ := (1 - r) / (n : ℝ)
  set δ_ε : ℝ := (1 - r - ε) / (n : ℝ)
  set J := gramOperator μ b
  set T : ℝ := realTrace J
  set lmax : ℝ := opMaxEigenvalue J
  set M : ℝ := T / lmax
  set s : ℝ := √((M - 1) / (n : ℝ))
  set ζ : ℝ := (1 + s) / (n : ℝ)
  set An := algLowerMat a n ε x w
  set Γ := discreteGramOperator b x w
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (hm.trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm_gt1 : (1 : ℝ) < m := by
    change (1 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  obtain ⟨hr_pos, -, hδ_pos, -, -⟩ := alg_A0_spec (ι := ι) hm hn
  have hr_pos' : 0 < r := hr_pos
  have hδ_pos' : 0 < δ := hδ_pos
  rw [algValidState_def] at hvalid
  obtain ⟨hw, -, hAn_pos, hΦn, hUp⟩ := hvalid
  refine ⟨?_, ?_⟩
  · have h_invΦ : δ / r ≤ (lowerPotential An)⁻¹ := by
      rw [← inv_div r δ]
      exact (inv_le_inv₀ (div_pos hr_pos' hδ_pos') (lowerPotential_pos hAn_pos)).mpr hΦn
    have hpsd : (An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have heq : An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          (An - (((lowerPotential An)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) +
            (((lowerPotential An)⁻¹ - δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext j₁ j₂; simp [sub_smul]
      rw [heq]; exact (posSemidef_sub_inv_lowerPotential hAn_pos).add
        (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΦ)))
    rw [le_minEigenvalue_iff_rayleigh (isHermitian_discreteGramMatrix a x w)]; intro v
    have hAn_ray := (posSemidef_sub_smul_one_iff_rayleigh hAn_pos.isHermitian (δ / r)).mp hpsd v
    have h_eq : An = discreteGramMatrix a x w +
        ((δ * m / r - (n : ℝ) * δ_ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hAn_def : An = algLowerInit n - ((n : ℝ) * δ_ε : ℂ) • (1 : Matrix ι ι ℂ) +
          discreteGramMatrix a x w := by
        dsimp only [An]; rw [algLowerMat_def]
      have hInit_def : algLowerInit (ι := ι) n = ((δ * m / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [algLowerInit_def]
      rw [hAn_def, hInit_def]
      ext j₁ j₂; simp [sub_smul]; ring
    have h_quad : (star v ⬝ᵥ (An *ᵥ v)).re = (star v ⬝ᵥ (discreteGramMatrix a x w *ᵥ v)).re +
        (δ * m / r - (n : ℝ) * δ_ε) * ∑ k : ι, ‖v k‖ ^ 2 := by
      rw [h_eq, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hsv : (star v ⬝ᵥ v).re = ∑ k : ι, ‖v k‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsv]
    have hcoeff : (1 - r) ^ 2 - ε = (δ / r) - (δ * m / r - (n : ℝ) * δ_ε) := by
      have hm_eq : m - 1 = (n : ℝ) * r ^ 2 := by
        dsimp [r]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hm_gt1.le) hn_pos.le)]
        field_simp [hn_pos.ne']
      have h1 : (δ / r) - (δ * m / r - (n : ℝ) * δ_ε) =
          (n : ℝ) * ((1 - r - ε) / (n : ℝ)) - (m - 1) * (((1 - r) / (n : ℝ)) / r) := by
        dsimp [δ, δ_ε]; ring
      rw [h1, hm_eq]; field_simp [hr_pos'.ne', hn_pos.ne']; ring
    have hnorm_nn : 0 ≤ ∑ k : ι, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  · have hlmax_pos : 0 < lmax := by
      have htr_pos : 0 < T := by
        have hone_ne : (1 : Ell2 𝕀 →L[ℂ] Ell2 𝕀) ≠ 0 := one_ne_zero
        have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one hone_ne
        change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
        simpa [T] using h1
      by_contra! hle
      have hle' : ‖J‖ ≤ 0 := by simpa [lmax, opMaxEigenvalue_def] using hle
      have hJ0 : J = 0 := norm_eq_zero.mp (le_antisymm hle' (norm_nonneg J))
      have hT0 : T = 0 := by simp [T, hJ0]
      linarith
    have hT_ge_lmax : lmax ≤ T :=
      opMaxEigenvalue_le_realTrace_of_isPositive hJ.isPositive hJ.nuclearENorm_lt_top
    have hΓ_pos : Γ.IsPositive := isPositive_discreteGramOperator b x fun i ↦ (hw i).le
    split_ifs at hUp with hM_ge
    · obtain ⟨hs_ge_inv, hs_pos, hζ_pos, -, -⟩ := alg_B0_spec hJ hn1 hM_ge
      have hs_ge_inv' : (n : ℝ)⁻¹ ≤ s := hs_ge_inv
      have hs_pos' : 0 < s := hs_pos
      have hζ_pos' : 0 < ζ := hζ_pos
      set Bn := algUpperOp μ b n x w
      have h_invΨ : ζ / s ≤ (upperPotential J Bn)⁻¹ := by
        rw [← inv_div s ζ]
        exact (inv_le_inv₀ (div_pos hs_pos' hζ_pos') (upperPotential_pos hJ hUp.1)).mpr hUp.2
      have hBn_sub_J : (Bn - ((ζ / s : ℝ) : ℂ) • J).IsPositive := by
        have heq : Bn - ((ζ / s : ℝ) : ℂ) • J =
            (Bn - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J) +
              (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change Bn v - ((ζ / s : ℝ) : ℂ) • J v =
            (Bn v - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J v) +
              (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J v
          rw [Complex.ofReal_sub, sub_smul]; abel
        rw [heq]
        exact (isPositive_sub_inv_upperPotential hJ.isPositive hJ.nuclearENorm_lt_top hUp.1).add
          (hJ.isPositive.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΨ)))
      have hJ_le_id : (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J).IsPositive :=
        (opMaxEigenvalue_le_iff_isPositive hJ.isPositive lmax).mp le_rfl
      have hcoeff_nn : 0 ≤ (n : ℝ) * ζ - ζ / s := by
        have h1 : ζ / s ≤ ζ * n := calc ζ / s = ζ * s⁻¹ := div_eq_mul_inv _ _
          _ ≤ ζ * n :=
            mul_le_mul_of_nonneg_left ((inv_le_comm₀ hs_pos' hn_pos).mpr hs_ge_inv') hζ_pos'.le
        linarith
      have hΓ_le : (((((1 + s) ^ 2 * lmax : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (Ell2 𝕀)) - Γ).IsPositive := by
        have hsum_pos :=
          hBn_sub_J.add (hJ_le_id.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hcoeff_nn))
        have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
        have hcoef_id : (ζ * T / s + ((n : ℝ) * ζ - ζ / s) * lmax) = (1 + s) ^ 2 * lmax := by
          have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
          have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
            have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
              dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
              field_simp [hn_pos.ne']
            linarith
          rw [hT_eq, hM_eq]; dsimp [ζ]; field_simp [hs_pos'.ne', hn_pos.ne']; ring
        have hBn_def : Bn = ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) +
            ((n : ℝ) * ζ : ℂ) • J - Γ := by
          dsimp only [Bn, Γ]; rw [algUpperOp_def, algUpperInit_def]
        have h_id_eq : (Bn - ((ζ / s : ℝ) : ℂ) • J) + ((n : ℝ) * ζ - ζ / s : ℝ) •
                (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J) =
              (((1 + s) ^ 2 * lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - Γ := by
          rw [← hcoef_id, hBn_def]
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
          module
        exact h_id_eq ▸ hsum_pos
      exact (opMaxEigenvalue_le_iff_isPositive hΓ_pos ((1 + s) ^ 2 * lmax)).mpr hΓ_le
    · have hΓ_le_T : opMaxEigenvalue Γ ≤ T := by
        rw [opMaxEigenvalue_le_iff_isPositive hΓ_pos T, ContinuousLinearMap.isPositive_def']
        refine ⟨(IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
          (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))).sub hΓ_pos.isSelfAdjoint, fun v ↦ ?_⟩
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        change 0 ≤ (⟪((T : ℝ) : ℂ) • v - Γ v, v⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hre : (⟪v, Γ v⟫_ℂ).re ≤ T * ‖v‖ ^ 2 := by
          rw [re_inner_discreteGramOperator]
          calc ∑ i : Fin n, w i * ‖⟪evalEll2 b (x i), v⟫_ℂ‖ ^ 2
              ≤ ∑ i : Fin n, w i * (‖evalEll2 b (x i)‖ * ‖v‖) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) (hw i).le
            _ = (∑ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2) * ‖v‖ ^ 2 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ ≤ (∑ _i : Fin n, T / (n : ℝ)) * ‖v‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hUp i) (sq_nonneg _)
            _ = T * ‖v‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_div_cancel₀ _ hn_pos.ne']
        have hre_pow : (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        change 0 ≤ T * (((‖v‖ : ℝ) : ℂ) ^ 2).re - (⟪v, Γ v⟫_ℂ).re
        rw [hre_pow]; linarith
      have hM_lt : M < 1 + 1 / (n : ℝ) := not_le.mp hM_ge
      have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_lt_inv : s < (n : ℝ)⁻¹ := by
        rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
        refine Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le) ?_
        rw [sq, div_eq_mul_inv]
        have h1 : M - 1 < (n : ℝ)⁻¹ := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
        exact mul_lt_mul_of_pos_right h1 (inv_pos.mpr hn_pos)
      have hM_le_sq : M ≤ (1 + s) ^ 2 := by
        have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
          have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
            dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
            field_simp [hn_pos.ne']
          linarith
        have hns_le_1 : (n : ℝ) * s ≤ 1 := by
          have := mul_lt_mul_of_pos_left hs_lt_inv hn_pos
          rw [mul_inv_cancel₀ hn_pos.ne'] at this; exact this.le
        have hns2 : (n : ℝ) * s ^ 2 ≤ s := calc (n : ℝ) * s ^ 2 = ((n : ℝ) * s) * s := by ring
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hns_le_1 hs_nn
          _ = s := one_mul s
        nlinarith
      have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
      exact hΓ_le_T.trans (hT_eq ▸ mul_le_mul_of_nonneg_right hM_le_sq hlmax_pos.le)

/-- Deterministic greedy subsampling over a finite candidate set `S : Finset D` (`CDKU.tex`,
Section 5, lines 1185–1193): if at every reachable state `k < n` some element of `S` passes
`algAcceptancePred`, then scanning an enumeration of `S` at each of the `n` stages selects the
first accepted candidate `x i ∈ S`, assigns positive weights `w i > 0`, and performs
`tests i = idx_i + 1` acceptance-test evaluations at stage `i` (rejecting the preceding `idx_i`
candidates in `S`) with `1 ≤ tests i ≤ S.card` and `∑ i, tests i ≤ n * S.card`. -/
theorem subsampling_greedy_search {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ}
    {b : 𝕀 → D → ℂ} (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2) (S : Finset D)
    (hS : ∀ (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ),
      k < n → (∀ i, x i ∈ S) → AlgValidState μ a b n ε x w →
      ∃ y ∈ S, algAcceptancePred μ a b n ε x w y) :
    ∃ (eS : Fin S.card ≃ ↥S) (x : Fin n → D) (w : Fin n → ℝ) (idx : Fin n → Fin S.card),
      (∀ i, x i = (eS (idx i)).1) ∧ (∀ i, x i ∈ S) ∧
      (∀ i : Fin n, ∀ j : Fin S.card, j < idx i →
        ¬ algAcceptancePred μ a b n ε (fun r : Fin i.1 ↦ x ⟨r.1, r.2.trans i.2⟩)
          (fun r : Fin i.1 ↦ w ⟨r.1, r.2.trans i.2⟩) (eS j).1) ∧
      ∑ i : Fin n, ((idx i).1 + 1) ≤ n * S.card ∧
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧
      (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
          (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  classical
  let eS : Fin S.card ≃ ↥S := S.equivFin.symm
  have h_ind : ∀ k : ℕ, k ≤ n →
      ∃ (x : Fin k → D) (w : Fin k → ℝ) (idx : Fin k → Fin S.card),
        (∀ i, x i = (eS (idx i)).1) ∧ (∀ i, x i ∈ S) ∧
        (∀ i : Fin k, ∀ j : Fin S.card, j < idx i →
          ¬ algAcceptancePred μ a b n ε (fun r : Fin i.1 ↦ x ⟨r.1, r.2.trans i.2⟩)
            (fun r : Fin i.1 ↦ w ⟨r.1, r.2.trans i.2⟩) (eS j).1) ∧
        AlgValidState μ a b n ε x w := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, algValidState_zero hJ hm hn ε⟩
    | succ k ih =>
      obtain ⟨x, w, idx, hx_eq, hxS, hmin_idx, hvalid⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨y₀, hy₀S, hy₀_acc⟩ := hS k x w (Nat.lt_of_succ_le hk) hxS hvalid
      let p : Fin S.card → Prop := fun j ↦ algAcceptancePred μ a b n ε x w (eS j).1
      have hex_p : ∃ j : Fin S.card, p j := by
        refine ⟨eS.symm ⟨y₀, hy₀S⟩, ?_⟩
        simpa [p] using hy₀_acc
      let j_new : Fin S.card := Fin.find p hex_p
      have hj_spec : algAcceptancePred μ a b n ε x w (eS j_new).1 := Fin.find_spec hex_p
      have hj_min : ∀ j : Fin S.card, j < j_new → ¬ algAcceptancePred μ a b n ε x w (eS j).1 :=
        fun j hj ↦ Fin.find_min hex_p hj
      let y_new : D := (eS j_new).1
      let w_new : ℝ := algStepWeight a n ε x w y_new
      refine ⟨Fin.snoc x y_new, Fin.snoc w w_new, Fin.snoc idx j_new, ?_, ?_, ?_,
        algValidState_snoc hJ hm hn hε_pos hε_lt hvalid hj_spec⟩
      · intro i
        refine Fin.lastCases (by simp [y_new]) (fun r ↦ by simp [hx_eq r]) i
      · intro i
        refine Fin.lastCases (by simp [y_new, (eS j_new).2]) (fun r ↦ by simp [hxS r]) i
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro j hj
          have hx_pre : (fun r : Fin k ↦
              Fin.snoc (α := fun _ ↦ D) x y_new ⟨r.1, r.2.trans (Fin.last k).2⟩) = x :=
            funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ D) y_new x r
          have hw_pre : (fun r : Fin k ↦
              Fin.snoc (α := fun _ ↦ ℝ) w w_new ⟨r.1, r.2.trans (Fin.last k).2⟩) = w :=
            funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) w_new w r
          change ¬ algAcceptancePred μ a b n ε
            (fun r : Fin k ↦ Fin.snoc (α := fun _ ↦ D) x y_new ⟨r.1, r.2.trans (Fin.last k).2⟩)
            (fun r : Fin k ↦ Fin.snoc (α := fun _ ↦ ℝ) w w_new ⟨r.1, r.2.trans (Fin.last k).2⟩)
            (eS j).1
          rw [hx_pre, hw_pre]
          exact hj_min j (by simpa using hj)
        · intro i₀ j hj
          have hx_pre : (fun r : Fin i₀.1 ↦
              Fin.snoc (α := fun _ ↦ D) x y_new ⟨r.1, r.2.trans i₀.castSucc.2⟩) =
                fun r : Fin i₀.1 ↦ x ⟨r.1, r.2.trans i₀.2⟩ :=
            funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ D) y_new x ⟨r.1, r.2.trans i₀.2⟩
          have hw_pre : (fun r : Fin i₀.1 ↦
              Fin.snoc (α := fun _ ↦ ℝ) w w_new ⟨r.1, r.2.trans i₀.castSucc.2⟩) =
                fun r : Fin i₀.1 ↦ w ⟨r.1, r.2.trans i₀.2⟩ :=
            funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) w_new w ⟨r.1, r.2.trans i₀.2⟩
          change ¬ algAcceptancePred μ a b n ε
            (fun r : Fin i₀.1 ↦
              Fin.snoc (α := fun _ ↦ D) x y_new ⟨r.1, r.2.trans i₀.castSucc.2⟩)
            (fun r : Fin i₀.1 ↦
              Fin.snoc (α := fun _ ↦ ℝ) w w_new ⟨r.1, r.2.trans i₀.castSucc.2⟩)
            (eS j).1
          rw [hx_pre, hw_pre]
          exact hmin_idx i₀ j (by simpa using hj)
  obtain ⟨x, w, idx, hx_eq, hxS, hmin_idx, hvalid⟩ := h_ind n le_rfl
  obtain ⟨hmin, hmax⟩ := algValidState_final_bounds hJ hm hn hε_lt hvalid
  rw [algValidState_def] at hvalid
  obtain ⟨hw, hmem, -, -, -⟩ := hvalid
  have hsum_tests : ∑ i : Fin n, ((idx i).1 + 1) ≤ n * S.card := by
    calc ∑ i : Fin n, ((idx i).1 + 1)
        ≤ ∑ _i : Fin n, S.card := Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt (idx i).2
      _ = n * S.card := by simp
  exact ⟨eS, x, w, idx, hx_eq, hxS, hmin_idx, hsum_tests, hw, hmem, hmin, hmax⟩

private lemma integral_finset_sum_dirac_complex {D : Type*} [MeasurableSpace D]
    [DiscreteMeasurableSpace D] (S : Finset D) {ν : D → ℝ} (hν : ∀ y ∈ S, 0 ≤ ν y) (g : D → ℂ) :
    Integrable g (∑ y ∈ S, ENNReal.ofReal (ν y) • Measure.dirac y) ∧
      ∫ y, g y ∂(∑ y ∈ S, ENNReal.ofReal (ν y) • Measure.dirac y) =
        ∑ y ∈ S, (ν y : ℂ) * g y := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert y₀ T hy₀T ih =>
    have hν₀ : 0 ≤ ν y₀ := hν y₀ (Finset.mem_insert_self y₀ T)
    have hνT : ∀ y ∈ T, 0 ≤ ν y := fun y hy ↦ hν y (Finset.mem_insert_of_mem hy)
    obtain ⟨hintT, heqT⟩ := ih hνT
    have hint₀ : Integrable g (ENNReal.ofReal (ν y₀) • Measure.dirac y₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hy₀T, Finset.sum_insert hy₀T]
    refine ⟨hint₀.add_measure hintT, ?_⟩
    rw [integral_add_measure hint₀ hintT, integral_smul_measure,
      ENNReal.toReal_ofReal hν₀, integral_dirac, heqT, Complex.real_smul]

private lemma memLp_two_finset_sum_dirac {D : Type*} [MeasurableSpace D]
    [DiscreteMeasurableSpace D] (S : Finset D) (ν : D → ℝ) (g : D → ℂ) :
    MemLp g 2 (∑ y ∈ S, ENNReal.ofReal (ν y) • Measure.dirac y) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert y₀ T hy₀T ih =>
    rw [Finset.sum_insert hy₀T]
    exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Discrete frame / quadrature sufficiency for candidate-set subsampling (`CDKU.tex`,
lines 1185–1193): if a finite candidate set `S : Finset D` carries nonnegative weights `ν : D → ℝ`
under which `a` is discrete-orthonormal (`∑_{y ∈ S} ν(y) a(y) a(y)^* = I`) and `b` has discrete
Gram operator equal to `gramOperator μ b`, then greedy search over `S` produces `x : Fin n → D`
(`x i ∈ S`) and positive weights `w : Fin n → ℝ` satisfying the modified-`δ` spectral bounds in at
most `n * S.card` acceptance-test evaluations. -/
theorem subsampling_of_discrete_frame {D ι 𝕀 : Type*} [MeasurableSpace D]
    [DiscreteMeasurableSpace D] [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀]
    [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ} {b : 𝕀 → D → ℂ}
    (hJ : IsTraceClassPosDef (gramOperator μ b)) (hm : 2 ≤ Fintype.card ι)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2)
    (S : Finset D) (ν : D → ℝ) (hν : ∀ y ∈ S, 0 ≤ ν y)
    (hb_S : ∀ y ∈ S, Memℓp (fun k ↦ b k y) 2)
    (hGa_S : ∑ y ∈ S, (ν y : ℂ) • outerMatrix (fun j ↦ a j y) = 1)
    (hGb_S : gramOperator (∑ y ∈ S, ENNReal.ofReal (ν y) • Measure.dirac y) b =
      gramOperator μ b) :
    ∃ (eS : Fin S.card ≃ ↥S) (x : Fin n → D) (w : Fin n → ℝ) (idx : Fin n → Fin S.card),
      (∀ i, x i = (eS (idx i)).1) ∧ (∀ i, x i ∈ S) ∧
      ∑ i : Fin n, ((idx i).1 + 1) ≤ n * S.card ∧
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧
      (1 - √(((Fintype.card ι : ℝ) - 1) / (n : ℝ))) ^ 2 - ε ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) /
          (n : ℝ))) ^ 2 * opMaxEigenvalue (gramOperator μ b) := by
  let μ_S : Measure D := ∑ y ∈ S, ENNReal.ofReal (ν y) • Measure.dirac y
  have ha_S : ∀ j : ι, MemLp (a j) 2 μ_S := fun j ↦ memLp_two_finset_sum_dirac S ν (a j)
  have hb_memLp_S : ∀ k : 𝕀, MemLp (b k) 2 μ_S := fun k ↦ memLp_two_finset_sum_dirac S ν (b k)
  have hI_S : gramMatrix μ_S a = 1 := by
    rw [← hGa_S]
    ext j₁ j₂
    rw [gramMatrix_apply, (integral_finset_sum_dirac_complex S hν _).2, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [outerMatrix_apply]
  have hsum_S : Summable fun k : 𝕀 ↦ ∫ y, ‖b k y‖ ^ 2 ∂μ_S := by
    have h1 : ∀ y ∈ S, Summable fun k : 𝕀 ↦ ν y * ‖b k y‖ ^ 2 := fun y hy ↦
      (((memℓp_gen_iff (by norm_num)).mp (hb_S y hy)).congr fun k ↦ by simp).mul_left (ν y)
    have hsum_fin : Summable fun k : 𝕀 ↦ ∑ y ∈ S, ν y * ‖b k y‖ ^ 2 :=
      summable_sum fun y hy ↦ h1 y hy
    refine hsum_fin.congr fun k ↦ ?_
    have hc := (integral_finset_sum_dirac_complex S hν (fun y ↦ ((‖b k y‖ ^ 2 : ℝ) : ℂ))).2
    have hre := congrArg Complex.re hc
    rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hJ_S : IsTraceClassPosDef (gramOperator μ_S b) := hGb_S.symm ▸ hJ
  have hS_step : ∀ (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ),
      k < n → (∀ i, x i ∈ S) → AlgValidState μ_S a b n ε x w →
      ∃ y ∈ S, algAcceptancePred μ_S a b n ε x w y := by
    intro k x w _ _ hvalid
    have hprob := algValidState_accept_prob_ge ha_S hI_S hb_memLp_S hsum_S hJ_S hm hn hε_pos hε_lt
      hvalid
    have hpos : 0 < (christoffelMeasure μ_S a).real {y : D | algAcceptancePred μ_S a b n ε x w y} :=
      (div_pos hε_pos (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hprob
    by_contra! hall
    have hsub : {y : D | algAcceptancePred μ_S a b n ε x w y} ⊆ (S : Set D)ᶜ :=
      fun y hy hyS ↦ hall y hyS hy
    have hnull_μS : μ_S (S : Set D)ᶜ = 0 := by
      classical
      have h_apply : ∀ T : Finset D,
          (∑ y ∈ T, ENNReal.ofReal (ν y) • Measure.dirac y) (S : Set D)ᶜ =
            ∑ y ∈ T, ENNReal.ofReal (ν y) * Measure.dirac y (S : Set D)ᶜ := by
        intro T; induction T using Finset.induction with
        | empty => simp
        | insert z U hzU ih => simp [Finset.sum_insert hzU, ih]
      rw [h_apply S]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [Measure.dirac_apply' y MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simp [hy]), mul_zero]
    have hnull_chr : christoffelMeasure μ_S a (S : Set D)ᶜ = 0 := by
      rw [christoffelMeasure_def]
      exact withDensity_absolutelyContinuous μ_S _ hnull_μS
    have hzero : (christoffelMeasure μ_S a).real {y : D | algAcceptancePred μ_S a b n ε x w y} =
        0 := by
      rw [Measure.real, measure_mono_null hsub hnull_chr, ENNReal.toReal_zero]
    linarith
  have hUop_eq : ∀ {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ),
      algUpperOp μ_S b n x w = algUpperOp μ b n x w := by
    intro k x w
    rw [algUpperOp_def, algUpperOp_def, algUpperInit_def, algUpperInit_def, hGb_S]
  have hvalid_iff : ∀ {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ),
      AlgValidState μ_S a b n ε x w ↔ AlgValidState μ a b n ε x w := by
    intro k x w
    rw [algValidState_def, algValidState_def, hUop_eq, hGb_S]
  have hacc_iff : ∀ {k : ℕ} (x : Fin k → D) (w : Fin k → ℝ) (y : D),
      algAcceptancePred μ_S a b n ε x w y ↔ algAcceptancePred μ a b n ε x w y := by
    intro k x w y
    rw [algAcceptancePred_def, algAcceptancePred_def, hUop_eq, hGb_S]
  obtain ⟨eS, x, w, idx, hx_eq, hxS, -, htests, hw, hmem, hmin, hmax⟩ :=
    subsampling_greedy_search hJ hm hn hε_pos hε_lt S
      (fun k x w hk hx hval ↦ by
        obtain ⟨y, hyS, hy_acc⟩ := hS_step k x w hk hx ((hvalid_iff x w).mpr hval)
        exact ⟨y, hyS, (hacc_iff x w y).mp hy_acc⟩)
  exact ⟨eS, x, w, idx, hx_eq, hxS, htests, hw, hmem, hmin, hmax⟩

end AlgorithmOne

/-! ### Negative-Binomial Expectation and Shifted-Geometric Runtime Dominance -/

section ShiftedGeometricRuntime

/-- Shifted geometric probability measure on `ℕ` supported on `{1, 2, ...}` with parameter `1 / 2`,
satisfying `ℙ(𝒢 = k) = 2^(-k)` for `k ≥ 1` (`CDKU.tex`, lines 1230 and 1602). -/
noncomputable def shiftedGeometricMeasure : Measure ℕ :=
  (geometricMeasure ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩).map (· + 1)

/-- Unfolding lemma for `shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_def :
    shiftedGeometricMeasure =
      (geometricMeasure ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩).map (· + 1) := by rfl

/-- `shiftedGeometricMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureShiftedGeometricMeasure :
    IsProbabilityMeasure shiftedGeometricMeasure := by
  rw [shiftedGeometricMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_add_const 1).aemeasurable).mpr
    inferInstance

/-- Exact probability mass function `ℙ(𝒢 = k + 1) = (1 / 2) ^ (k + 1)` of
`shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_real_singleton_succ (k : ℕ) :
    shiftedGeometricMeasure.real {k + 1} = ((1 : ℝ) / 2) ^ (k + 1) := by
  let p_half : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hp_ne : p_half ≠ 0 := by
    intro h
    have hc : (p_half : ℝ) = 0 := congrArg Subtype.val h
    change (1 : ℝ) / 2 = 0 at hc
    norm_num at hc
  rw [shiftedGeometricMeasure_def, Measure.real,
    Measure.map_apply (measurable_add_const 1) MeasurableSet.of_discrete]
  have hpre : (· + 1) ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext m; simp
  rw [hpre, ← Measure.real, geometricMeasure_real_singleton hp_ne k]
  change (1 - (1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) = ((1 : ℝ) / 2) ^ (k + 1)
  ring

/-- Upper-tail formula `ℙ(𝒢 > k) = (1 / 2) ^ k` (`ℙ(𝒢 ≥ k + 1) = 2^(-k)`) for
`shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_real_Ioi (k : ℕ) :
    shiftedGeometricMeasure.real {g : ℕ | k < g} = ((1 : ℝ) / 2) ^ k := by
  let p_half : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hp_ne : p_half ≠ 0 := by
    intro h
    have hc : (p_half : ℝ) = 0 := congrArg Subtype.val h
    change (1 : ℝ) / 2 = 0 at hc
    norm_num at hc
  rw [shiftedGeometricMeasure_def, Measure.real,
    Measure.map_apply (measurable_add_const 1) MeasurableSet.of_discrete]
  have hpre : (· + 1) ⁻¹' {g : ℕ | k < g} = {m : ℕ | k ≤ m} := by ext m; simp
  rw [hpre, ← Measure.real, TauCeti.Probability.geometricMeasure_real_Ici hp_ne k]
  change (1 - (1 : ℝ) / 2) ^ k = ((1 : ℝ) / 2) ^ k
  ring

/-- Number of proposals tested in a single stage before the first accepted sample in `A ⊆ D`
(counting the accepted proposal itself, taking value `⊤` if no proposal is ever accepted):
`singleStageTrialCount A u = 1 + ∑' k : ℕ, 1_{∀ j ≤ k, u j ∉ A}`. -/
noncomputable def singleStageTrialCount {D : Type*} (A : Set D) (u : ℕ → D) : ℝ≥0∞ :=
  1 + ∑' k : ℕ, ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator 1 u

/-- Unfolding lemma for `singleStageTrialCount`. -/
theorem singleStageTrialCount_def {D : Type*} (A : Set D) (u : ℕ → D) :
    singleStageTrialCount A u =
      1 + ∑' k : ℕ, ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator 1 u := by rfl

/-- Total number of proposals tested across `n` sequential acceptance stages on sample paths
`ω : Fin n × ℕ → D`, equal to `∑ i : Fin n, singleStageTrialCount (A i) (fun k ↦ ω (i, k))`. -/
noncomputable def sequentialStageTrialCount {D : Type*} {n : ℕ} (A : Fin n → Set D)
    (ω : Fin n × ℕ → D) : ℝ≥0∞ :=
  ∑ i : Fin n, singleStageTrialCount (A i) (fun k ↦ ω (i, k))

/-- Unfolding lemma for `sequentialStageTrialCount`. -/
theorem sequentialStageTrialCount_def {D : Type*} {n : ℕ} (A : Fin n → Set D)
    (ω : Fin n × ℕ → D) :
    sequentialStageTrialCount A ω =
      ∑ i : Fin n, singleStageTrialCount (A i) (fun k ↦ ω (i, k)) := by rfl

/-- Exact hitting-time characterization: if `u m ∈ A` and `u j ∉ A` for all `j < m`, then
`singleStageTrialCount A u = m + 1`. -/
theorem singleStageTrialCount_eq_of_first_hit {D : Type*} {A : Set D} {u : ℕ → D} {m : ℕ}
    (hm : u m ∈ A) (hprev : ∀ j < m, u j ∉ A) :
    singleStageTrialCount A u = (m + 1 : ℝ≥0∞) := by
  rw [singleStageTrialCount_def, tsum_eq_sum (s := Finset.range m)]
  · have hsum : ∑ k ∈ Finset.range m,
        ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u = m := by
      calc ∑ k ∈ Finset.range m,
            ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u
          = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < m := Finset.mem_range.mp hk
            exact Set.indicator_of_mem (fun j hj ↦ hprev j (lt_of_le_of_lt hj hk_lt)) 1
        _ = m := by simp
    rw [hsum, add_comm]
  · intro k hk
    have hmk : m ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    refine Set.indicator_of_notMem ?_ 1
    intro hall
    exact hall m hmk hm

/-- Exact survival-event equivalence: for every `M : ℕ`, `singleStageTrialCount A u ≤ M` if and
only if at least one of the first `M` proposals `{u 0, ..., u (M - 1)}` belongs to `A`. -/
theorem singleStageTrialCount_le_iff {D : Type*} (A : Set D) (u : ℕ → D) (M : ℕ) :
    singleStageTrialCount A u ≤ (M : ℝ≥0∞) ↔ ∃ j < M, u j ∈ A := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [singleStageTrialCount_def]
  · refine ⟨fun hle ↦ ?_, fun ⟨j, hjM, hju⟩ ↦ ?_⟩
    · by_contra! hall
      obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
      have hsub : ∑ k ∈ Finset.range (M' + 1),
          ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u ≤
            ∑' k : ℕ,
              ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u :=
        sum_le_tsum (Finset.range (M' + 1))
      have hval : ∑ k ∈ Finset.range (M' + 1),
          ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u =
            (M' + 1 : ℝ≥0∞) := by
        calc ∑ k ∈ Finset.range (M' + 1),
              ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u
            = ∑ _k ∈ Finset.range (M' + 1), (1 : ℝ≥0∞) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_lt : k < M' + 1 := Finset.mem_range.mp hk
              exact Set.indicator_of_mem (fun j hj ↦ hall j (lt_of_le_of_lt hj hk_lt)) 1
          _ = (M' + 1 : ℝ≥0∞) := by simp
      have hge : (1 : ℝ≥0∞) + (M' + 1 : ℝ≥0∞) ≤ singleStageTrialCount A u := by
        rw [singleStageTrialCount_def, ← hval]
        exact add_le_add_right hsub 1
      have hlt : (M' + 1 : ℝ≥0∞) < (1 : ℝ≥0∞) + (M' + 1 : ℝ≥0∞) := by
        norm_cast; omega
      exact not_lt_of_ge (hge.trans hle) (by simpa [Nat.cast_add] using hlt)
    · have hex : ∃ j, u j ∈ A := ⟨j, hju⟩
      let m := Nat.find hex
      have hm_in : u m ∈ A := Nat.find_spec hex
      have hm_min : ∀ r < m, u r ∉ A := fun r hr ↦ Nat.find_min hex hr
      have hm_le : m ≤ j := Nat.find_min' hex hju
      have hm_lt_M : m + 1 ≤ M := Nat.succ_le_of_lt (lt_of_le_of_lt hm_le hjM)
      rw [singleStageTrialCount_eq_of_first_hit hm_in hm_min]
      exact_mod_cast hm_lt_M

private lemma measurableSet_failPrefix {D : Type*} [MeasurableSpace D] {A : Set D}
    (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {v : ℕ → D | ∀ j ≤ k, v j ∉ A} := by
  have heq : {v : ℕ → D | ∀ j ≤ k, v j ∉ A} =
      (Finset.range (k + 1) : Set ℕ).pi fun _ ↦ Aᶜ := by
    ext v; simp
  rw [heq]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hA.compl

private lemma measurable_singleStageTrialCount {D : Type*} [MeasurableSpace D] {A : Set D}
    (hA : MeasurableSet A) :
    Measurable (singleStageTrialCount A) := by
  have hfun : singleStageTrialCount A =
      fun u : ℕ → D ↦ 1 + ∑' k : ℕ,
        ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u :=
    funext fun u ↦ singleStageTrialCount_def A u
  rw [hfun]
  exact measurable_const.add <| Measurable.tsum fun k ↦
    (measurable_const : Measurable fun _ : ℕ → D ↦ (1 : ℝ≥0∞)).indicator
      (measurableSet_failPrefix hA k)

private lemma measurable_sequentialStageTrialCount {D : Type*} [MeasurableSpace D] {n : ℕ}
    {A : Fin n → Set D} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (sequentialStageTrialCount A) := by
  have hfun : sequentialStageTrialCount A =
      fun ω : Fin n × ℕ → D ↦ ∑ i : Fin n, singleStageTrialCount (A i) (fun k ↦ ω (i, k)) :=
    funext fun ω ↦ sequentialStageTrialCount_def A ω
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hproj : Measurable fun (ω : Fin n × ℕ → D) (k : ℕ) ↦ ω (i, k) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (i, k)
  exact (measurable_singleStageTrialCount (hA i)).comp hproj

private lemma lintegral_singleStageTrialCount_le {D : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsProbabilityMeasure ρ] {A : Set D} (hA : MeasurableSet A)
    {p : ℝ} (hp : 0 < p) (hprob : p ≤ ρ.real A) :
    ∫⁻ u, singleStageTrialCount A u ∂Measure.infinitePi (fun _ : ℕ ↦ ρ) ≤
      ENNReal.ofReal (1 / p) := by
  set P := Measure.infinitePi (fun _ : ℕ ↦ ρ)
  have hp_le1 : p ≤ 1 := hprob.trans (by
    rw [Measure.real]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one |>.trans_eq ENNReal.toReal_one)
  have hfail_prob (k : ℕ) :
      P {v : ℕ → D | ∀ j ≤ k, v j ∉ A} ≤ ENNReal.ofReal ((1 - p) ^ (k + 1)) := by
    have heq : {v : ℕ → D | ∀ j ≤ k, v j ∉ A} =
        Set.pi (Finset.range (k + 1)) (fun _ : ℕ ↦ Aᶜ) := by
      ext v; simp
    rw [heq, Measure.infinitePi_pi _ (fun _ _ ↦ hA.compl), Finset.prod_const, Finset.card_range]
    have hcompl_real : ρ.real Aᶜ ≤ 1 - p := by
      rw [probReal_compl_eq_one_sub hA]; linarith
    have hcompl : ρ Aᶜ ≤ ENNReal.ofReal (1 - p) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hcompl_real
    calc (ρ Aᶜ) ^ (k + 1)
        ≤ (ENNReal.ofReal (1 - p)) ^ (k + 1) := pow_le_pow_left' hcompl (k + 1)
      _ = ENNReal.ofReal ((1 - p) ^ (k + 1)) :=
          (ENNReal.ofReal_pow (sub_nonneg.mpr hp_le1) (k + 1)).symm
  have h_ind_meas (k : ℕ) :
      AEMeasurable (({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator
        (1 : (ℕ → D) → ℝ≥0∞)) P :=
    ((measurable_const : Measurable (fun _ : ℕ → D ↦ (1 : ℝ≥0∞))).indicator
      (measurableSet_failPrefix hA k)).aemeasurable
  simp_rw [singleStageTrialCount_def]
  have hadd : ∫⁻ u, (1 + ∑' k : ℕ,
      ({v : ℕ → D | ∀ j ≤ k, v j ∉ A} : Set (ℕ → D)).indicator (1 : (ℕ → D) → ℝ≥0∞) u) ∂P =
        1 + ∑' k : ℕ, P {v : ℕ → D | ∀ j ≤ k, v j ∉ A} := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum h_ind_meas]
    congr 1; refine tsum_congr fun k ↦ ?_
    exact lintegral_indicator_one (measurableSet_failPrefix hA k)
  rw [hadd]
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le1
  have h1p_lt1 : 1 - p < 1 := by linarith
  have hsum_geom : Summable fun k : ℕ ↦ (1 - p) ^ (k + 1) :=
    (summable_geometric_of_lt_one h1p_nn h1p_lt1).comp_injective Nat.succ_injective
  have htsum_le : ∑' k : ℕ, P {v : ℕ → D | ∀ j ≤ k, v j ∉ A} ≤
      ENNReal.ofReal (∑' k : ℕ, (1 - p) ^ (k + 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg h1p_nn (k + 1)) hsum_geom]
    exact tsum_le_tsum hfail_prob
  have hgeom_val : 1 + ∑' k : ℕ, (1 - p) ^ (k + 1) = 1 / p := by
    have h0 := tsum_geometric_of_lt_one h1p_nn h1p_lt1
    have hsplit : ∑' k : ℕ, (1 - p) ^ k = 1 + ∑' k : ℕ, (1 - p) ^ (k + 1) := by
      rw [(summable_geometric_of_lt_one h1p_nn h1p_lt1).tsum_eq_zero_add, pow_zero]
    rw [← hsplit, h0, sub_sub_cancel, one_div]
  calc (1 : ℝ≥0∞) + ∑' k : ℕ, P {v : ℕ → D | ∀ j ≤ k, v j ∉ A}
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal (∑' k : ℕ, (1 - p) ^ (k + 1)) := by
        rw [ENNReal.ofReal_one]; exact add_le_add_right htsum_le 1
    _ = ENNReal.ofReal (1 + ∑' k : ℕ, (1 - p) ^ (k + 1)) :=
        (ENNReal.ofReal_add zero_le_one (tsum_nonneg fun k ↦ pow_nonneg h1p_nn (k + 1))).symm
    _ = ENNReal.ofReal (1 / p) := by rw [hgeom_val]

/-- Negative-binomial expectation and shifted-geometric stochastic dominance (`CDKU.tex`,
lines 1228–1230, 1334, and 1602): if `n` sequential stages each accept an i.i.d. proposal from a
probability measure `ρ` on a measurable set `A i ⊆ D` with probability `ρ.real (A i) ≥ p > 0`,
then:
1. the expected total number of proposals `sequentialStageTrialCount A` over `n` independent
   streams `(ω (i, ·))_{i < n}` is at most `n / p`, and
2. across independent restarts with per-attempt budget `B = ⌈2 n / p⌉`, the number of attempts
   until termination within `B` proposals is stochastically dominated in every upper tail `k ≥ 0`
   by `shiftedGeometricMeasure` (`ℙ(all k attempts exceed B) ≤ (1 / 2)^k = ℙ(𝒢 > k)`), so total
   proposals are stochastically dominated in tail probability by `⌈2 n / p⌉ · 𝒢`. -/
theorem sequentialStageTrialCount_expectation_and_shiftedGeometric_tail
    {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {n : ℕ} {A : Fin n → Set D} (hA : ∀ i, MeasurableSet (A i))
    {p : ℝ} (hp : 0 < p) (hprob : ∀ i, p ≤ ρ.real (A i)) :
    let P_one := Measure.infinitePi (fun _ : Fin n × ℕ ↦ ρ)
    let B : ℕ := Nat.ceil (2 * (n : ℝ) / p)
    let P_rep := Measure.infinitePi (fun _ : ℕ ↦ P_one)
    Measurable (sequentialStageTrialCount A) ∧
      ∫⁻ ω, sequentialStageTrialCount A ω ∂P_one ≤ ENNReal.ofReal ((n : ℝ) / p) ∧
      ∀ k : ℕ,
        P_rep.real {ξ : ℕ → (Fin n × ℕ → D) |
          ∀ r < k, (B : ℝ≥0∞) < sequentialStageTrialCount A (ξ r)} ≤
          shiftedGeometricMeasure.real {g : ℕ | k < g} := by
  intro P_one B P_rep
  have hmeas_tot : Measurable (sequentialStageTrialCount A) :=
    measurable_sequentialStageTrialCount hA
  have hexp : ∫⁻ ω, sequentialStageTrialCount A ω ∂P_one ≤ ENNReal.ofReal ((n : ℝ) / p) := by
    simp_rw [sequentialStageTrialCount_def]
    rw [lintegral_finsetSum Finset.univ fun i _ ↦ ?_]
    · calc ∑ i : Fin n, ∫⁻ ω, singleStageTrialCount (A i) (fun k ↦ ω (i, k)) ∂P_one
          ≤ ∑ _i : Fin n, ENNReal.ofReal (1 / p) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let φ_i : ℕ → Fin n × ℕ := fun k ↦ (i, k)
            have hφ_inj : Function.Injective φ_i := fun k₁ k₂ h ↦ congrArg Prod.snd h
            have hproj_meas : Measurable fun (ω : Fin n × ℕ → D) (k : ℕ) ↦ ω (i, k) :=
              Measurable.of_eval fun k ↦ measurable_pi_apply (i, k)
            have hmap : P_one.map (fun ω k ↦ ω (i, k)) = Measure.infinitePi (fun _ : ℕ ↦ ρ) :=
              Measure.map_infinitePi_infinitePi_of_inj hφ_inj
            rw [← lintegral_map (measurable_singleStageTrialCount (hA i)) hproj_meas, hmap]
            exact lintegral_singleStageTrialCount_le ρ (hA i) hp (hprob i)
        _ = (n : ℝ≥0∞) * ENNReal.ofReal (1 / p) := by simp
        _ = ENNReal.ofReal ((n : ℝ) / p) := by
            rw [← ENNReal.ofReal_natCast n,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_one_div]
    · have hproj_meas : Measurable fun (ω : Fin n × ℕ → D) (k : ℕ) ↦ ω (i, k) :=
        Measurable.of_eval fun k ↦ measurable_pi_apply (i, k)
      exact (measurable_singleStageTrialCount (hA i)).comp hproj_meas
  refine ⟨hmeas_tot, hexp, fun k ↦ ?_⟩
  rw [shiftedGeometricMeasure_real_Ioi k]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hemp : {ξ : ℕ → (Fin 0 × ℕ → D) |
          ∀ r < k, (B : ℝ≥0∞) < sequentialStageTrialCount A (ξ r)} = ∅ := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        refine ⟨0, hk_pos, ?_⟩
        simp [sequentialStageTrialCount_def]
      rw [hemp, measureReal_empty]
      positivity
  · have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hB_ge : 2 * (n : ℝ) / p ≤ (B : ℝ) := Nat.le_ceil _
    have hB_pos_r : 0 < (B : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hp) hB_ge
    have hB_ne0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp hB_pos_r).ne'
    have hB_ne_top : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    let E_fail : Set (Fin n × ℕ → D) := {ω | (B : ℝ≥0∞) < sequentialStageTrialCount A ω}
    have hE_meas : MeasurableSet E_fail := measurableSet_lt measurable_const hmeas_tot
    have hE_sub : E_fail ⊆ {ω | (B : ℝ≥0∞) ≤ sequentialStageTrialCount A ω} :=
      fun _ hlt ↦ le_of_lt (show (B : ℝ≥0∞) < _ from hlt)
    have hmarkov : P_one E_fail ≤ ENNReal.ofReal ((1 : ℝ) / 2) := by
      have hm1 : (B : ℝ≥0∞) * P_one E_fail ≤ ENNReal.ofReal ((n : ℝ) / p) :=
        (mul_le_mul_of_nonneg_left (measure_mono hE_sub) zero_le).trans
          ((mul_meas_ge_le_lintegral hmeas_tot (B : ℝ≥0∞)).trans hexp)
      have hhalf : ENNReal.ofReal ((n : ℝ) / p) ≤ (B : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / 2) := by
        rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_mul hB_pos_r.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right hB_ge (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        have hsimp : (2 * (n : ℝ) / p) * ((1 : ℝ) / 2) = (n : ℝ) / p := by
          field_simp [hp.ne']
        linarith
      exact (ENNReal.mul_le_mul_iff_right hB_ne0 hB_ne_top).mp (hm1.trans hhalf)
    have hset_eq : {ξ : ℕ → (Fin n × ℕ → D) | ∀ r < k, ξ r ∈ E_fail} =
        Set.pi (Finset.range k) (fun _ : ℕ ↦ E_fail) := by
      ext ξ; simp
    have hprod_le : P_rep {ξ : ℕ → (Fin n × ℕ → D) | ∀ r < k, ξ r ∈ E_fail} ≤
        ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
      rw [hset_eq, Measure.infinitePi_pi _ (fun _ _ ↦ hE_meas), Finset.prod_const,
        Finset.card_range]
      calc (P_one E_fail) ^ k
          ≤ (ENNReal.ofReal ((1 : ℝ) / 2)) ^ k := pow_le_pow_left' hmarkov k
        _ = ENNReal.ofReal (((1 : ℝ) / 2) ^ k) :=
            (ENNReal.ofReal_pow (by positivity) k).symm
    calc P_rep.real {ξ : ℕ → (Fin n × ℕ → D) | ∀ r < k, ξ r ∈ E_fail}
        ≤ (ENNReal.ofReal (((1 : ℝ) / 2) ^ k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
      _ = ((1 : ℝ) / 2) ^ k := ENNReal.toReal_ofReal (by positivity)

/-- Explicit `O(m^2)` and `O(m^(2θ + 1))` Christoffel / rejection-sampling parameter bounds at
`n = 2 m` (`m ≥ 2`, `ε = (1 - r)^2 / 2`):
1. `1 - √((m - 1) / (2 m)) > 1 / 4`, so the per-step Christoffel acceptance probability satisfies
   `(1 - r)^2 / (2 m) > 1 / (32 m)` and the expected number of Christoffel draws across `2 m`
   stages satisfies `2 m / ((1 - r)^2 / (2 m)) < 64 m^2` (budget `⌈128 m^2⌉` per geometric
   epoch);
2. under the uniform basis bound `∑_{k < m} |a_k(x)|^2 ≤ C_η^2 m^(2θ)` (`θ ≥ 1 / 2`, `C_η > 0`),
   combining the rejection-sampling envelope `C_η^2 m^(2θ - 1)` from `μ` to `christoffelMeasure`
   gives per-draw combined acceptance probability `> 1 / (32 C_η^2 m^(2θ))` and expected raw `μ`
   proposals `< 64 C_η^2 m^(2θ + 1)`. -/
theorem christoffel_two_mul_acceptance_and_budget_bounds {m : ℕ} (hm : 2 ≤ m)
    {C_η θ : ℝ} (hC : 0 < C_η) (_hθ : 1 / 2 ≤ θ) :
    let r : ℝ := √(((m : ℝ) - 1) / (2 * (m : ℝ)))
    let p_chr : ℝ := (1 - r) ^ 2 / (2 * (m : ℝ))
    let M_rej : ℝ := C_η ^ 2 * (m : ℝ) ^ (2 * θ - 1)
    1 / 4 < 1 - r ∧
      1 / (32 * (m : ℝ)) < p_chr ∧
      (2 * (m : ℝ)) / p_chr < 64 * (m : ℝ) ^ 2 ∧
      1 / (32 * C_η ^ 2 * (m : ℝ) ^ (2 * θ)) < p_chr / M_rej ∧
      (2 * (m : ℝ)) / (p_chr / M_rej) < 64 * C_η ^ 2 * (m : ℝ) ^ (2 * θ + 1) := by
  intro r p_chr M_rej
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hr_lt : r < 3 / 4 := by
    rw [show (3 / 4 : ℝ) = √((3 / 4 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) h2m_pos.le) ?_
    rw [div_lt_iff₀ h2m_pos]
    nlinarith
  have h1r_gt : 1 / 4 < 1 - r := by linarith
  have h1r_sq_gt : 1 / 16 < (1 - r) ^ 2 := by nlinarith
  have hp_gt : 1 / (32 * (m : ℝ)) < p_chr := by
    dsimp [p_chr]
    calc 1 / (32 * (m : ℝ)) = (1 / 16) / (2 * (m : ℝ)) := by ring
      _ < (1 - r) ^ 2 / (2 * (m : ℝ)) := (div_lt_div_iff_of_pos_right h2m_pos).mpr h1r_sq_gt
  have hp_pos : 0 < p_chr := lt_trans (by positivity) hp_gt
  have hbud1 : (2 * (m : ℝ)) / p_chr < 64 * (m : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hp_pos]
    have hmul := mul_lt_mul_of_pos_left hp_gt (show 0 < 64 * (m : ℝ) ^ 2 by positivity)
    have h64 : 64 * (m : ℝ) ^ 2 * (1 / (32 * (m : ℝ))) = 2 * (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hM_pos : 0 < M_rej := mul_pos (sq_pos_of_pos hC) (Real.rpow_pos_of_pos hm_pos _)
  have hp_rej_gt : 1 / (32 * C_η ^ 2 * (m : ℝ) ^ (2 * θ)) < p_chr / M_rej := by
    have hdenom : 32 * (m : ℝ) * M_rej = 32 * C_η ^ 2 * (m : ℝ) ^ (2 * θ) := by
      dsimp [M_rej]
      have hpow : (m : ℝ) * (m : ℝ) ^ (2 * θ - 1) = (m : ℝ) ^ (2 * θ) := by
        have h1 : (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (2 * θ - 1) = (m : ℝ) ^ (1 + (2 * θ - 1)) :=
          (Real.rpow_add hm_pos 1 (2 * θ - 1)).symm
        rw [Real.rpow_one] at h1
        exact h1.trans (by congr 1; ring)
      calc 32 * (m : ℝ) * (C_η ^ 2 * (m : ℝ) ^ (2 * θ - 1))
          = 32 * C_η ^ 2 * ((m : ℝ) * (m : ℝ) ^ (2 * θ - 1)) := by ring
        _ = 32 * C_η ^ 2 * (m : ℝ) ^ (2 * θ) := by rw [hpow]
    rw [← hdenom, ← div_div]
    exact (div_lt_div_iff_of_pos_right hM_pos).mpr hp_gt
  have hbud2 : (2 * (m : ℝ)) / (p_chr / M_rej) < 64 * C_η ^ 2 * (m : ℝ) ^ (2 * θ + 1) := by
    have heq1 : (2 * (m : ℝ)) / (p_chr / M_rej) = ((2 * (m : ℝ)) / p_chr) * M_rej := by
      field_simp [hp_pos.ne', hM_pos.ne']
    have heq2 : 64 * (m : ℝ) ^ 2 * M_rej = 64 * C_η ^ 2 * (m : ℝ) ^ (2 * θ + 1) := by
      dsimp [M_rej]
      have hpow : (m : ℝ) ^ 2 * (m : ℝ) ^ (2 * θ - 1) = (m : ℝ) ^ (2 * θ + 1) := by
        have h1 : (m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (2 * θ - 1) = (m : ℝ) ^ (2 + (2 * θ - 1)) :=
          (Real.rpow_add hm_pos 2 (2 * θ - 1)).symm
        rw [Real.rpow_two] at h1
        exact h1.trans (by congr 1; ring)
      calc 64 * (m : ℝ) ^ 2 * (C_η ^ 2 * (m : ℝ) ^ (2 * θ - 1))
          = 64 * C_η ^ 2 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (2 * θ - 1)) := by ring
        _ = 64 * C_η ^ 2 * (m : ℝ) ^ (2 * θ + 1) := by rw [hpow]
    rw [heq1, ← heq2]
    exact mul_lt_mul_of_pos_right hbud1 hM_pos
  exact ⟨h1r_gt, hp_gt, hbud1, hp_rej_gt, hbud2⟩

end ShiftedGeometricRuntime

end Papers.arxiv_2602_18719
