module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2607_07572.ClassicalBounds
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_07572.QuantumChernoff

/-!
# Quantum Sample-Complexity Lower Bounds: Propositions 1–2

This module formalizes Propositions 1 and 2 of Section 2 (`main.tex:138-191`, Appendix A
`main.tex:510-561`) of `arXiv:2607.07572`, together with the shared Helstrom-discrimination
helpers and trivial-class counterexample construction reused in `TheoremLowerBound`.

## Main results

* `opposite_pair_sample_complexity_lower_bound`: unconditional quantum fidelity lower bound
  `ln(1 / (4 δ (1 - δ))) / (-ln F) ≤ t_{Q, C}(ε, δ)` for any class with an opposite pair.
* `proposition_first_lower_bound`: **Proposition 1** (`first_lower_bound`, `main.tex:138-146`),
  repaired with `IsNontrivial C` (and corollary `proposition_first_lower_bound_of_two_le_evcDim`).
* `proposition_first_lower_bound_counterexample_trivial`: standard-Lean-axioms counterexample
  showing why `IsNontrivial C` is necessary for the `1 / ε` term in Proposition 1.
* `proposition_two_state_sample_complexity`: **Proposition 2** (`main.tex:157-191`), showing
  tight `Θ(ln(1 / δ) (1 / ε + 1 / (-ln F)))` sample complexity for `C = 2^{{|ψ₁⟩, |ψ₂⟩}}`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset MeasureTheory Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Shared arithmetic and Helstrom-discrimination helpers -/

private theorem traceNorm_finset_sum_le {κ α : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset α) (f : α → Matrix κ κ ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Helper: `(1 / 2) * ln(1 / δ) ≤ -ln(4 δ (1 - δ))` for `0 < δ ≤ 1 / 100`. -/
theorem half_log_inv_le_negLog_four_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    (1 / 2 : ℝ) * Real.log (1 / δ) ≤ -Real.log (4 * δ * (1 - δ)) := by
  have h1m : 0 < 1 - δ := by linarith
  have hpos : 0 < 4 * δ * (1 - δ) := by positivity
  have hle : 4 * δ * (1 - δ) ≤ 4 * δ := by nlinarith
  have hlog_le : Real.log (4 * δ * (1 - δ)) ≤ Real.log (4 * δ) := Real.log_le_log hpos hle
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc
        (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
  have h100 : (4 : ℝ) ≤ Real.log (1 / δ) :=
    four_le_log_100.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  have h4d : -Real.log (4 * δ) = Real.log (1 / δ) - Real.log 4 := by
    rw [Real.log_mul (by norm_num) hδ0.ne', one_div, Real.log_inv]; ring
  linarith

/-- Helstrom discrimination bound from disjoint `(ε, δ)`-PAC success events for two labeled
example distributions `(D, c)` and `(D', c')`. -/
theorem helstrom_from_disjoint_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1} {t : ℕ}
    (L : QuantumLearner X t) {D D' : FinDist X} {c c' : X → Bool} {ε δ : ℝ}
    (hfail₁ : (L.prob (matrixTensorPower t (exampleState D c))
      (isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c))
      {ω | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ)
    (hfail₂ : (L.prob (matrixTensorPower t (exampleState D' c'))
      (isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D' c'))
      {ω | ε < D'.conceptDist (L.decode ω) c'}).toReal ≤ δ)
    (hdisj : ∀ ω, D.conceptDist (L.decode ω) c ≤ ε → ε < D'.conceptDist (L.decode ω) c') :
    1 - 2 * δ ≤
      traceDistance (matrixTensorPower t (exampleState D c))
        (matrixTensorPower t (exampleState D' c')) := by
  let ρ₁ := matrixTensorPower t (exampleState D c)
  let ρ₂ := matrixTensorPower t (exampleState D' c')
  have hρ₁ : IsDensityMatrix ρ₁ :=
    isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c)
  have hρ₂ : IsDensityMatrix ρ₂ :=
    isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D' c')
  let S : Set L.Outcome := {ω | D.conceptDist (L.decode ω) c ≤ ε}
  have hS_meas : MeasurableSet S := L.measurableSet_succEvent D c ε
  have hSc_eq : Sᶜ = {ω | ε < D.conceptDist (L.decode ω) c} := by
    ext ω; simp [S, not_le]
  have hp1_compl : (L.prob ρ₁ hρ₁ Sᶜ).toReal ≤ δ := by rwa [hSc_eq]
  have hsub : S ⊆ {ω | ε < D'.conceptDist (L.decode ω) c'} := hdisj
  have hp2_S : (L.prob ρ₂ hρ₂ S).toReal ≤ δ :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hfail₂
  have hcompl : ∀ (ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ) (hρ : IsDensityMatrix ρ),
      (L.prob ρ hρ S).toReal + (L.prob ρ hρ Sᶜ).toReal = 1 := fun ρ hρ => by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
  have hhel := helstrom_success_le (L.eventPOVM hS_meas) hρ₁ hρ₂
  rw [L.eventPOVM_densityProb_false hS_meas hρ₁, L.eventPOVM_densityProb_true hS_meas hρ₂] at hhel
  linarith [hcompl ρ₁ hρ₁, hcompl ρ₂ hρ₂]

/-- Arithmetic helper converting `1 - 2 δ ≤ √(1 - q)` into `q ≤ 4 δ (1 - δ)`. -/
theorem pow_le_four_mul_of_one_sub_two_le_sqrt {δ q : ℝ}
    (hδ_lt : δ < 1 / 2) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : 1 - 2 * δ ≤ Real.sqrt (1 - q)) :
    q ≤ 4 * δ * (1 - δ) := by
  have h1 : 0 ≤ 1 - 2 * δ := by linarith
  have hsq : (1 - 2 * δ) ^ 2 ≤ (Real.sqrt (1 - q)) ^ 2 :=
    pow_le_pow_left₀ h1 h 2
  rw [Real.sq_sqrt (by linarith)] at hsq
  nlinarith

/-! ### Proposition 1 (`first_lower_bound`, `main.tex:138-146`, Appendix A) -/

/-- Exact pure-state branch trace-distance bound for `t` copies of an opposite pair under the
uniform distribution (`main.tex:545-553`). -/
private theorem opposite_pair_traceDistance_tensorPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {ψ₁ ψ₂ : X} (hne : ψ₁ ≠ ψ₂) {c₁ c₂ : X → Bool}
    (hc₁₁ : c₁ ψ₁ = true) (hc₁₂ : c₁ ψ₂ = false)
    (hc₂₁ : c₂ ψ₁ = false) (hc₂₂ : c₂ ψ₂ = true) (t : ℕ) :
    let D := FinDist.twoPoint hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    traceDistance (matrixTensorPower t (exampleState D c₁))
        (matrixTensorPower t (exampleState D c₂)) ≤
      Real.sqrt (1 - (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ t) := by
  intro D
  have hsupp : D.supp ⊆ {ψ₁, ψ₂} := fun x hx => by
    simpa using FinDist.twoPoint_supp_subset hne _ _ hx
  have hσ₁ : exampleState D c₁ =
      (1 / 2 : ℝ) • (pureState ψ₁.1 ⊗ₖ pureState (ketBool true)) +
      (1 / 2 : ℝ) • (pureState ψ₂.1 ⊗ₖ pureState (ketBool false)) := by
    rw [exampleState_eq_sum_of_subset D hsupp c₁, Finset.sum_pair hne,
      FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd, hc₁₁, hc₁₂]
    norm_num
  have hσ₂ : exampleState D c₂ =
      (1 / 2 : ℝ) • (pureState ψ₁.1 ⊗ₖ pureState (ketBool false)) +
      (1 / 2 : ℝ) • (pureState ψ₂.1 ⊗ₖ pureState (ketBool true)) := by
    rw [exampleState_eq_sum_of_subset D hsupp c₂, Finset.sum_pair hne,
      FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd, hc₂₁, hc₂₂]
    norm_num
  -- Branch pure states indexed by label strings `b : Fin t → Bool`.
  let φ₁ : (Fin t → Bool) → EuclideanSpace ℂ (Fin t → ι × Bool) := fun b =>
    WithLp.toLp 2 fun u => ∏ j : Fin t,
      ((if b j then ψ₁.1 else ψ₂.1).ofLp (u j).1 * (ketBool (b j)).ofLp (u j).2)
  let φ₂ : (Fin t → Bool) → EuclideanSpace ℂ (Fin t → ι × Bool) := fun b =>
    WithLp.toLp 2 fun u => ∏ j : Fin t,
      ((if b j then ψ₂.1 else ψ₁.1).ofLp (u j).1 * (ketBool (b j)).ofLp (u j).2)
  have hnorm_branch : ∀ (f : Fin t → EuclideanSpace ℂ ι) (b : Fin t → Bool),
      (∀ j, ‖f j‖ = 1) →
      ‖(WithLp.toLp 2 fun u : Fin t → ι × Bool =>
          ∏ j : Fin t, (f j).ofLp (u j).1 * (ketBool (b j)).ofLp (u j).2 :
          EuclideanSpace ℂ (Fin t → ι × Bool))‖ = 1 := by
    intro f b hf
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    have hterm : ∀ u : Fin t → ι × Bool,
        ‖∏ j : Fin t, (f j).ofLp (u j).1 * (ketBool (b j)).ofLp (u j).2‖ ^ 2 =
          ∏ j : Fin t, (‖(f j).ofLp (u j).1‖ ^ 2 * ‖(ketBool (b j)).ofLp (u j).2‖ ^ 2) := by
      intro u
      rw [norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by rw [norm_mul, mul_pow]
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (j : Fin t) (p : ι × Bool) =>
      ‖(f j).ofLp p.1‖ ^ 2 * ‖(ketBool (b j)).ofLp p.2‖ ^ 2)).symm]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ i : ι, ∑ c : Bool, ‖(f j).ofLp i‖ ^ 2 * ‖(ketBool (b j)).ofLp c‖ ^ 2) =
        (∑ i : ι, ‖(f j).ofLp i‖ ^ 2) * (∑ c : Bool, ‖(ketBool (b j)).ofLp c‖ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [hsplit, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, hf j, norm_ketBool]
    norm_num
  have hφ₁_norm : ∀ b, ‖φ₁ b‖ = 1 := fun b =>
    hnorm_branch (fun j => if b j then ψ₁.1 else ψ₂.1) b fun j => by
      split_ifs <;> [exact hX ψ₁.1 ψ₁.2; exact hX ψ₂.1 ψ₂.2]
  have hφ₂_norm : ∀ b, ‖φ₂ b‖ = 1 := fun b =>
    hnorm_branch (fun j => if b j then ψ₂.1 else ψ₁.1) b fun j => by
      split_ifs <;> [exact hX ψ₂.1 ψ₂.2; exact hX ψ₁.1 ψ₁.2]
  have hinner_branch : ∀ b : Fin t → Bool,
      ‖inner ℂ (φ₁ b) (φ₂ b)‖ ^ 2 = (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ t := by
    intro b
    have hinner_eq : inner ℂ (φ₁ b) (φ₂ b) =
        ∏ j : Fin t, inner ℂ (if b j then ψ₁.1 else ψ₂.1) (if b j then ψ₂.1 else ψ₁.1) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ u : Fin t → ι × Bool,
          inner ℂ ((φ₁ b).ofLp u) ((φ₂ b).ofLp u) =
            ∏ j : Fin t, (((if b j then ψ₂.1 else ψ₁.1).ofLp (u j).1 *
              (starRingEnd ℂ) ((if b j then ψ₁.1 else ψ₂.1).ofLp (u j).1)) *
              ((ketBool (b j)).ofLp (u j).2 * (starRingEnd ℂ) ((ketBool (b j)).ofLp (u j).2))) := by
        intro u
        simp only [φ₁, φ₂, RCLike.inner_apply, map_prod, map_mul, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [(Fintype.prod_sum (fun (j : Fin t) (p : ι × Bool) =>
        ((if b j then ψ₂.1 else ψ₁.1).ofLp p.1 *
          (starRingEnd ℂ) ((if b j then ψ₁.1 else ψ₂.1).ofLp p.1)) *
        ((ketBool (b j)).ofLp p.2 * (starRingEnd ℂ) ((ketBool (b j)).ofLp p.2)))).symm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      have hsplit : (∑ i : ι, ∑ c : Bool,
          ((if b j then ψ₂.1 else ψ₁.1).ofLp i *
            (starRingEnd ℂ) ((if b j then ψ₁.1 else ψ₂.1).ofLp i)) *
          ((ketBool (b j)).ofLp c * (starRingEnd ℂ) ((ketBool (b j)).ofLp c))) =
          (∑ i : ι, (if b j then ψ₂.1 else ψ₁.1).ofLp i *
            (starRingEnd ℂ) ((if b j then ψ₁.1 else ψ₂.1).ofLp i)) *
          (∑ c : Bool, (ketBool (b j)).ofLp c * (starRingEnd ℂ) ((ketBool (b j)).ofLp c)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      rw [hsplit]
      have hket1 : ∑ c : Bool, (ketBool (b j)).ofLp c * (starRingEnd ℂ) ((ketBool (b j)).ofLp c) =
          1 := by
        cases b j <;> simp [ketBool_apply]
      rw [hket1, mul_one, PiLp.inner_apply]
      rfl
    rw [hinner_eq, norm_prod, ← Finset.prod_pow]
    have hfac : ∀ j : Fin t,
        ‖inner ℂ (if b j then ψ₁.1 else ψ₂.1) (if b j then ψ₂.1 else ψ₁.1)‖ ^ 2 =
          ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 := fun j => by
      cases b j
      · simp [norm_inner_symm]
      · simp
    simp [hfac]
  -- Expand both tensor powers as uniform averages over `b : Fin t → Bool`.
  have hexp₁ : matrixTensorPower t (exampleState D c₁) =
      ∑ b : Fin t → Bool, ((1 / 2 : ℝ) ^ t) • pureState (φ₁ b) := by
    ext u v
    rw [matrixTensorPower_apply, Matrix.sum_apply]
    have hterm : ∀ b : Fin t → Bool,
        (((1 / 2 : ℝ) ^ t) • pureState (φ₁ b)) u v =
          ∏ j : Fin t, (((1 / 2 : ℝ) : ℂ) *
            (pureState (if b j then ψ₁.1 else ψ₂.1) ⊗ₖ pureState (ketBool (b j))) (u j) (v j)) := by
      intro b
      simp only [Matrix.smul_apply, pureState_apply, φ₁, Complex.real_smul,
        Matrix.kroneckerMap_apply, star_prod, star_mul']
      rw [Complex.ofReal_pow,
        show ((1 / 2 : ℝ) : ℂ) ^ t = ∏ _ : Fin t, ((1 / 2 : ℝ) : ℂ) by simp,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun b _ => hterm b,
      (Fintype.prod_sum (fun (j : Fin t) (x : Bool) =>
        (((1 / 2 : ℝ) : ℂ) *
          (pureState (if x then ψ₁.1 else ψ₂.1) ⊗ₖ pureState (ketBool x)) (u j) (v j)))).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hσ₁, Fintype.sum_bool]
    simp [Complex.real_smul]
  have hexp₂ : matrixTensorPower t (exampleState D c₂) =
      ∑ b : Fin t → Bool, ((1 / 2 : ℝ) ^ t) • pureState (φ₂ b) := by
    ext u v
    rw [matrixTensorPower_apply, Matrix.sum_apply]
    have hterm : ∀ b : Fin t → Bool,
        (((1 / 2 : ℝ) ^ t) • pureState (φ₂ b)) u v =
          ∏ j : Fin t, (((1 / 2 : ℝ) : ℂ) *
            (pureState (if b j then ψ₂.1 else ψ₁.1) ⊗ₖ pureState (ketBool (b j))) (u j) (v j)) := by
      intro b
      simp only [Matrix.smul_apply, pureState_apply, φ₂, Complex.real_smul,
        Matrix.kroneckerMap_apply, star_prod, star_mul']
      rw [Complex.ofReal_pow,
        show ((1 / 2 : ℝ) : ℂ) ^ t = ∏ _ : Fin t, ((1 / 2 : ℝ) : ℂ) by simp,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun b _ => hterm b,
      (Fintype.prod_sum (fun (j : Fin t) (x : Bool) =>
        (((1 / 2 : ℝ) : ℂ) *
          (pureState (if x then ψ₂.1 else ψ₁.1) ⊗ₖ pureState (ketBool x)) (u j) (v j)))).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hσ₂, Fintype.sum_bool]
    simp [Complex.real_smul, add_comm]
  rw [traceDistance, hexp₁, hexp₂, ← Finset.sum_sub_distrib]
  have hsub : (∑ b : Fin t → Bool,
        (((1 / 2 : ℝ) ^ t) • pureState (φ₁ b) - ((1 / 2 : ℝ) ^ t) • pureState (φ₂ b))) =
      ∑ b : Fin t → Bool, ((1 / 2 : ℝ) ^ t) • (pureState (φ₁ b) - pureState (φ₂ b)) :=
    Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
  rw [hsub]
  calc
    (∑ b : Fin t → Bool, ((1 / 2 : ℝ) ^ t) • (pureState (φ₁ b) - pureState (φ₂ b))).traceNorm / 2 ≤
        (∑ b : Fin t → Bool,
          (((1 / 2 : ℝ) ^ t) • (pureState (φ₁ b) - pureState (φ₂ b))).traceNorm) / 2 :=
      div_le_div_of_nonneg_right (traceNorm_finset_sum_le _ _) (by norm_num)
    _ = ∑ b : Fin t → Bool,
        ((1 / 2 : ℝ) ^ t) * traceDistance (pureState (φ₁ b)) (pureState (φ₂ b)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ((1 / 2 : ℝ) ^ t) • (pureState (φ₁ b) - pureState (φ₂ b)) =
          ((((1 / 2 : ℝ) ^ t : ℝ) : ℂ) • (pureState (φ₁ b) - pureState (φ₂ b))) from rfl,
        Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        traceDistance, mul_div_assoc]
    _ = ∑ _b : Fin t → Bool, ((1 / 2 : ℝ) ^ t) * Real.sqrt (1 - (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ t) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [traceDistance_pureState (hφ₁_norm b) (hφ₂_norm b), hinner_branch b]
    _ = Real.sqrt (1 - (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ t) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Unconditional per-pair fidelity lower bound (`main.tex:558`): if `{ψ₁, ψ₂}` is an opposite
pair with respect to `C` and `t` copies suffice for `(ε, δ)`-PAC learning (`0 < ε < 1 / 2`,
`0 < δ < 1 / 2`), then `|⟨ψ₁ | ψ₂⟩|^{2t} ≤ 4 δ (1 - δ)`. -/
theorem opposite_pair_fidelity_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {ψ₁ ψ₂ : X} (hopp : IsOppositePair C ψ₁ ψ₂)
    {t : ℕ} {ε δ : ℝ} (hε_lt : ε < 1 / 2) (hδ_lt : δ < 1 / 2)
    (hlearn : IsQuantumPACLearnerFor hX t ε δ C) :
    (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ t ≤ 4 * δ * (1 - δ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₁, hc₂₂, hc₁₂, hc₂₁⟩ := isOppositePair_iff.mp hopp
  have hne : ψ₁ ≠ ψ₂ := fun h => by rw [h, hc₁₂] at hc₁₁; cases hc₁₁
  obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp hlearn
  let D := FinDist.twoPoint hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hdist12 : D.conceptDist c₁ c₂ = 1 := by
    have hsupp : D.supp ⊆ {ψ₁, ψ₂} := fun x hx => by
      simpa using FinDist.twoPoint_supp_subset hne _ _ hx
    rw [D.conceptDist_eq_sum_of_subset hsupp, Finset.sum_pair hne,
      FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd, hc₁₁, hc₁₂, hc₂₁, hc₂₂]
    norm_num
  have hhel := helstrom_from_disjoint_succ (hX := hX) L (hL D c₁ hc₁) (hL D c₂ hc₂) fun ω hle => by
    have htri := D.conceptDist_triangle c₁ (L.decode ω) c₂
    rw [D.conceptDist_comm c₁ (L.decode ω)] at htri
    linarith
  have htd := opposite_pair_traceDistance_tensorPower hX hne hc₁₁ hc₁₂ hc₂₁ hc₂₂ t
  have hcs : ‖inner ℂ ψ₁.1 ψ₂.1‖ ≤ 1 := by
    calc
      ‖inner ℂ ψ₁.1 ψ₂.1‖ ≤ ‖ψ₁.1‖ * ‖ψ₂.1‖ := norm_inner_le_norm ψ₁.1 ψ₂.1
      _ = 1 := by rw [hX ψ₁.1 ψ₁.2, hX ψ₂.1 ψ₂.2, mul_one]
  have hF0 : 0 ≤ ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 := sq_nonneg _
  have hF1 : ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (inner ℂ ψ₁.1 ψ₂.1)]
  exact pow_le_four_mul_of_one_sub_two_le_sqrt hδ_lt (pow_nonneg hF0 t) (pow_le_one₀ hF0 hF1)
    (hhel.trans htd)

/-- Unconditional quantum fidelity lower bound (`main.tex:558`, holds without `IsNontrivial C`):
if `C` has at least one opposite pair, then for all `0 < ε < 1 / 2` and `0 < δ < 1 / 2`,
`ln(1 / (4 δ (1 - δ))) / (-ln F) ≤ t_{Q, C}(ε, δ)`. -/
theorem opposite_pair_sample_complexity_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hopp : ∃ ψ ψ' : X, IsOppositePair C ψ ψ')
    {ε δ : ℝ} (hε_lt : ε < 1 / 2) (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2) :
    negLogENNReal (4 * δ * (1 - δ)) / negLogENNReal (maxOppositeFidelity C) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  refine le_quantumSampleComplexity_toENNReal fun t ht => ?_
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have h4lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith
  obtain ⟨ψ₀, ψ₀', h0⟩ := hopp
  have ht_pos : 1 ≤ t := by
    by_contra h0t
    have ht0 : t = 0 := by omega
    subst ht0
    have hpow := opposite_pair_fidelity_pow_le h0 hε_lt hδ_lt ht
    simp at hpow; linarith
  -- Bound `maxOppositeFidelity C ≤ (4 δ (1 - δ))^(1 / t)`, hence `F^t ≤ 4 δ (1 - δ)`.
  have hFt : (maxOppositeFidelity C) ^ t ≤ 4 * δ * (1 - δ) := by
    have hle_root : maxOppositeFidelity C ≤ (4 * δ * (1 - δ)) ^ ((1 : ℝ) / (t : ℝ)) := by
      refine maxOppositeFidelity_le_of_forall (Real.rpow_nonneg h4pos.le _) fun ψ ψ' h => ?_
      have hpow := opposite_pair_fidelity_pow_le h hε_lt hδ_lt ht
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      calc
        ‖inner ℂ ψ.1 ψ'.1‖ ^ 2 = ((‖inner ℂ ψ.1 ψ'.1‖ ^ 2) ^ (t : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) := by
          rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel htR.ne', Real.rpow_one]
        _ = ((‖inner ℂ ψ.1 ψ'.1‖ ^ 2) ^ t) ^ ((1 : ℝ) / (t : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (4 * δ * (1 - δ)) ^ ((1 : ℝ) / (t : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (sq_nonneg _) t) hpow (by positivity)
    have hFnn : 0 ≤ maxOppositeFidelity C :=
      (sq_nonneg _).trans (le_maxOppositeFidelity hX h0)
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    calc
      (maxOppositeFidelity C) ^ t = (maxOppositeFidelity C) ^ (t : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ ((4 * δ * (1 - δ)) ^ ((1 : ℝ) / (t : ℝ))) ^ (t : ℝ) :=
        Real.rpow_le_rpow hFnn hle_root htR.le
      _ = 4 * δ * (1 - δ) := by
        rw [← Real.rpow_mul h4pos.le, one_div_mul_cancel htR.ne', Real.rpow_one]
  by_cases hFpos : 0 < maxOppositeFidelity C
  · have hFlt1 : maxOppositeFidelity C < 1 := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ (maxOppositeFidelity C) ^ t := one_le_pow₀ hge
      linarith
    have hnegF_pos : 0 < -Real.log (maxOppositeFidelity C) :=
      neg_pos.mpr (Real.log_neg hFpos hFlt1)
    rw [negLogENNReal_pos h4pos, negLogENNReal_pos hFpos,
      ← ENNReal.ofReal_div_of_pos hnegF_pos, ← ENNReal.ofReal_natCast t]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hnegF_pos]
    have hlog := Real.log_le_log (pow_pos hFpos t) hFt
    rw [Real.log_pow] at hlog
    linarith
  · have hF0 : maxOppositeFidelity C ≤ 0 := not_lt.mp hFpos
    rw [negLogENNReal_nonpos hF0, ENNReal.div_top]
    exact bot_le

/-- Remark (`main.tex:152`): if `F = 1`, then `C` is not quantum PAC-learnable. -/
theorem not_isQuantumPACLearnable_of_maxOppositeFidelity_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hF : maxOppositeFidelity C = 1) :
    ¬ IsQuantumPACLearnable hX C := by
  intro hlearn
  have hopp : ∃ ψ ψ' : X, IsOppositePair C ψ ψ' := by
    by_contra hemp
    push Not at hemp
    have hle : maxOppositeFidelity C ≤ 0 := maxOppositeFidelity_le_of_forall le_rfl fun ψ ψ' h =>
      absurd h (hemp ψ ψ')
    linarith
  obtain ⟨t, ht⟩ := (isQuantumPACLearnable_iff.mp hlearn) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlb := opposite_pair_sample_complexity_lower_bound (hX := hX) hopp
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hle_t : (quantumSampleComplexity hX C (1 / 4) (1 / 4) : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
    exact_mod_cast quantumSampleComplexity_le_of_isLearner ht
  have hcomb := hlb.trans hle_t
  rw [hF, negLogENNReal_one, negLogENNReal_pos (by norm_num : (0 : ℝ) < 4 * (1 / 4) * (1 - 1 / 4))]
    at hcomb
  have hlog_pos : 0 < -Real.log (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) := by
    have : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) < 1 := by norm_num
    exact neg_pos.mpr (Real.log_neg (by norm_num) this)
  have hne0 : ENNReal.ofReal (-Real.log (4 * (1 / 4 : ℝ) * (1 - 1 / 4))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  rw [ENNReal.div_zero hne0] at hcomb
  exact ENNReal.natCast_ne_top t (top_unique hcomb)

/-- **Proposition 1 (`first_lower_bound`, `main.tex:138-146`)**, repaired with the standard
nontriviality condition `IsNontrivial C` (automatic whenever `2 ≤ evcDim C`):
for `0 < ε ≤ 1 / 8` and `0 < δ ≤ 1 / 100`, with universal constant `c_L = 1 / 256`,
`c_L * (d / ε + ln(1 / δ) * (1 / ε + 1 / (-ln F))) ≤ t_{Q, C}(ε, δ)`. -/
theorem proposition_first_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hnt : IsNontrivial C)
    (hopp : ∃ ψ ψ' : X, IsOppositePair C ψ ψ')
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
              (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  have hcl := classical_sample_complexity_lower_bound (hX := hX) hnt hε0 hε_le hδ0 hδ_le
  have hqu := opposite_pair_sample_complexity_lower_bound (hX := hX) hopp (ε := ε) (δ := δ)
    (by linarith) hδ0 (by linarith)
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hhalf_log : ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) ≤
      negLogENNReal (4 * δ * (1 - δ)) := by
    rw [negLogENNReal_pos h4pos]
    exact ENNReal.ofReal_le_ofReal (half_log_inv_le_negLog_four_delta hδ0 hδ_le)
  have hqu2 : ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
    calc
      ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C)))
          = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.log (1 / δ))) /
              negLogENNReal (maxOppositeFidelity C) := by
        rw [mul_one_div, mul_div_assoc]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) /
            negLogENNReal (maxOppositeFidelity C) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ negLogENNReal (4 * δ * (1 - δ)) / negLogENNReal (maxOppositeFidelity C) :=
        ENNReal.div_le_div_right hhalf_log _
      _ ≤ (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := hqu
  set T : ℝ≥0∞ := (quantumSampleComplexity hX C ε δ : ℝ≥0∞)
  have hA : ENNReal.ofReal (1 / 256) *
      ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
        ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε)) ≤
      ENNReal.ofReal (1 / 2) * T := by
    have hsplit : (evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
        ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε) =
        ((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε := by
      rw [mul_one_div, ENNReal.add_div]
    rw [hsplit, show ENNReal.ofReal (1 / 256) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 128) by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num, mul_assoc]
    exact mul_le_mul_right hcl _
  have hB : ENNReal.ofReal (1 / 256) *
      (ENNReal.ofReal (Real.log (1 / δ)) *
        ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) ≤
      ENNReal.ofReal (1 / 2) * T := by
    have hc : ENNReal.ofReal (1 / 256) ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc
      _ ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) *
            (ENNReal.ofReal (Real.log (1 / δ)) *
              ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) :=
        mul_le_mul_left hc _
      _ = ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (Real.log (1 / δ)) *
              ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C)))) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2) * T := mul_le_mul_right hqu2 _
  have hsum : ENNReal.ofReal (1 / 2) * T + ENNReal.ofReal (1 / 2) * T = T := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
              (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C)))
      = ENNReal.ofReal (1 / 256) *
          ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
            ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε)) +
        ENNReal.ofReal (1 / 256) *
          (ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) := by ring
    _ ≤ ENNReal.ofReal (1 / 2) * T + ENNReal.ofReal (1 / 2) * T := add_le_add hA hB
    _ = T := hsum

/-- Corollary of Proposition 1 (`main.tex:136`): when `2 ≤ evcDim C`, both `IsNontrivial C` and
the existence of an opposite pair hold automatically. -/
theorem proposition_first_lower_bound_of_two_le_evcDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hd : (2 : ℕ∞) ≤ evcDim C)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
              (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) :=
  proposition_first_lower_bound (isNontrivial_of_two_le_evcDim hd)
    (exists_isOppositePair_of_two_le_evcDim hd) hε0 hε_le hδ0 hδ_le

/-! ### Case-1 counterexample for unguarded Proposition 1 and Theorem 1 on trivial classes -/

/-- Orthogonal two-state domain `{|0⟩, |1⟩} ⊂ ℂ²` for the trivial-class counterexample. -/
noncomputable def orthDomain : Set (EuclideanSpace ℂ Bool) := {ketBool false, ketBool true}

theorem orthDomain_norm : ∀ ψ ∈ orthDomain, ‖ψ‖ = 1 := by
  rintro ψ (rfl | rfl) <;> exact norm_ketBool _

/-- Trivial concept class `C = {c₁, c₂}` on `{|0⟩, |1⟩}` where `c₁(|0⟩) = 1, c₁(|1⟩) = 0` and
`c₂(|0⟩) = 0, c₂(|1⟩) = 1`: has opposite pair `{|0⟩, |1⟩}` and `evcDim C = 1`, yet `1` sample
identifies the concept exactly for all `ε, δ > 0`. -/
noncomputable def trivialOppositeClass : ConceptClass orthDomain Bool :=
  { fun x => decide (x.1 = ketBool false), fun x => decide (x.1 = ketBool true) }

theorem ketBool_false_ne_true : ketBool false ≠ ketBool true := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp false) h
  simp [ketBool_apply] at h0

theorem trivialOppositeClass_learner (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    IsQuantumPACLearnerFor orthDomain_norm 1 ε δ trivialOppositeClass := by
  rw [isQuantumPACLearnerFor_iff]
  -- Measure the 1-copy computational basis `(i, b) : Bool × Bool` and decode by `i == b`!
  let M : POVM (Fin 1 → Bool × Bool) (Fin 1 → Bool × Bool) := POVM.basis
  let decode : (Fin 1 → Bool × Bool) → orthDomain → Bool := fun u x =>
    if (u 0).1 = (u 0).2 then decide (x.1 = ketBool true) else decide (x.1 = ketBool false)
  refine ⟨QuantumLearner.ofPOVM M decode, fun D c hc => ?_⟩
  have hρ := isDensityMatrix_matrixTensorPower 1 (isDensityMatrix_exampleState orthDomain_norm D c)
  refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M decode hρ
    {ω : Fin 1 → Bool × Bool | ε < D.conceptDist (decode ω) c})).trans ?_
  have hdiag_zero : ∀ u : Fin 1 → Bool × Bool,
      u ∈ ({ω : Fin 1 → Bool × Bool | ε < D.conceptDist (decode ω) c}).toFinite.toFinset →
      M.densityProb (matrixTensorPower 1 (exampleState D c)) u = 0 := by
    intro u hu
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
    rw [POVM.densityProb_basis, matrixTensorPower_apply, Fin.prod_univ_one, exampleState_apply]
    simp only [ite_true, labelBlock_eq_sum, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hcx
    · simp only [Matrix.smul_apply, pureState_apply, Complex.real_smul]
      have hx2 := x.2
      simp only [orthDomain, Set.mem_insert_iff, Set.mem_singleton_iff] at hx2
      rcases hx2 with hx0 | hx1
      · cases hu1 : (u 0).1
        · have hdec : decode u = c := by
            rcases hc with rfl | rfl
            · have hb : (u 0).2 = true := by dsimp only at hcx; rw [← hcx, hx0]; simp
              funext y; simp [decode, hu1, hb]
            · have hb : (u 0).2 = false := by
                dsimp only at hcx; rw [← hcx, hx0]; simp [ketBool_false_ne_true]
              funext y; simp [decode, hu1, hb]
          have h0 : D.conceptDist (decode u) c = 0 := by rw [hdec, D.conceptDist_self]
          linarith
        · simp [hx0, ketBool_apply]
      · cases hu1 : (u 0).1
        · simp [hx1, ketBool_apply]
        · have hdec : decode u = c := by
            rcases hc with rfl | rfl
            · have hb : (u 0).2 = false := by
                dsimp only at hcx; rw [← hcx, hx1]; simp [ketBool_false_ne_true.symm]
              funext y; simp [decode, hu1, hb]
            · have hb : (u 0).2 = true := by dsimp only at hcx; rw [← hcx, hx1]; simp
              funext y; simp [decode, hu1, hb]
          have h0 : D.conceptDist (decode u) c = 0 := by rw [hdec, D.conceptDist_self]
          linarith
    · simp
  rw [Finset.sum_eq_zero hdiag_zero]
  exact hδ0.le

theorem trivialOppositeClass_has_opp_and_evcDim :
    (∃ ψ ψ' : orthDomain, IsOppositePair trivialOppositeClass ψ ψ') ∧
      evcDim trivialOppositeClass = 1 := by
  let x₀ : orthDomain := ⟨ketBool false, Or.inl rfl⟩
  let x₁ : orthDomain := ⟨ketBool true, Or.inr rfl⟩
  constructor
  · refine ⟨x₀, x₁, ?_⟩
    rw [isOppositePair_iff]
    refine ⟨fun x => decide (x.1 = ketBool false), Or.inl rfl,
      fun x => decide (x.1 = ketBool true), Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · simp [x₀]
    · simp [x₁]
    · simp [x₁, ketBool_false_ne_true.symm]
    · simp [x₀, ketBool_false_ne_true]
  · refine le_antisymm ?_ ?_
    · refine evcDim_le_iff.mpr fun W hW => ?_
      have hcard : W.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2 : 2 ≤ W.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
        obtain ⟨c, hc, hce⟩ := hW ∅ (Set.empty_subset _)
        have hca : c a = false := by
          by_contra h; have ht : c a = true := by cases h' : c a <;> simp_all
          exact (hce ▸ ⟨ht, ha⟩ : a ∈ (∅ : Set orthDomain))
        have hcb : c b = false := by
          by_contra h; have ht : c b = true := by cases h' : c b <;> simp_all
          exact (hce ▸ ⟨ht, hb⟩ : b ∈ (∅ : Set orthDomain))
        have ha2 := a.2
        have hb2 := b.2
        simp only [orthDomain, Set.mem_insert_iff, Set.mem_singleton_iff] at ha2 hb2
        rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
        · exact hab (Subtype.ext (ha0.trans hb0.symm))
        · rcases hc with rfl | rfl
          · simp [ha0] at hca
          · simp [hb1] at hcb
        · rcases hc with rfl | rfl
          · simp [hb0] at hcb
          · simp [ha1] at hca
        · exact hab (Subtype.ext (ha1.trans hb1.symm))
      exact Nat.cast_le.mpr hcard
    · refine le_trans ?_ (SetShatters.card_le_evcDim (W := {x₀}) ?_)
      · simp
      · intro T hT
        by_cases hx0 : x₀ ∈ T
        · refine ⟨fun x => decide (x.1 = ketBool false), Or.inl rfl, Set.ext fun y => ?_⟩
          by_cases hy : y = x₀
          · subst hy; simp [x₀, hx0]
          · simp [hy, show y ∉ T from fun hyt =>
              hy (Finset.mem_singleton.mp (Finset.mem_coe.mp (hT hyt)))]
        · refine ⟨fun x => decide (x.1 = ketBool true), Or.inr rfl, Set.ext fun y => ?_⟩
          by_cases hy : y = x₀
          · subst hy; simp [x₀, hx0, ketBool_false_ne_true]
          · simp [hy, show y ∉ T from fun hyt =>
              hy (Finset.mem_singleton.mp (Finset.mem_coe.mp (hT hyt)))]

/-- **Case-1 refutation of unguarded Proposition 1 (`main.tex:138-146`)**: without `IsNontrivial C`,
there is a concept class `C` with an opposite pair (`evcDim C = 1`) that violates
`c_L * (d / ε + ln(1 / δ) * (1 / ε + 1 / (-ln F))) ≤ t_{Q, C}(ε, δ)` for every `c_L > 0`. -/
theorem proposition_first_lower_bound_counterexample_trivial :
    ∀ cL : ℝ, 0 < cL →
      ∃ (X : Set (EuclideanSpace ℂ Bool)) (hX : ∀ ψ ∈ X, ‖ψ‖ = 1) (C : ConceptClass X Bool),
        (∃ ψ ψ' : X, IsOppositePair C ψ ψ') ∧
        ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧
          (quantumSampleComplexity hX C ε δ : ℝ≥0∞) <
            ENNReal.ofReal cL *
              ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
                ENNReal.ofReal (Real.log (1 / δ)) *
                  ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
                    (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) := by
  intro cL hcL
  refine ⟨orthDomain, orthDomain_norm, trivialOppositeClass,
    trivialOppositeClass_has_opp_and_evcDim.1, min (1 / 8) (cL / 2), 1 / 100,
    lt_min (by norm_num) (by positivity), min_le_left _ _, by norm_num, le_rfl, ?_⟩
  set ε := min (1 / 8 : ℝ) (cL / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ cL / 2 := min_le_right _ _
  have hq_le : (quantumSampleComplexity orthDomain_norm trivialOppositeClass ε (1 / 100) : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) := by
    exact_mod_cast quantumSampleComplexity_le_of_isLearner
      (trivialOppositeClass_learner ε (1 / 100) hε0 (by norm_num))
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal cL *
      ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε) := by
    rw [trivialOppositeClass_has_opp_and_evcDim.2, ENat.toENNReal_one,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_div_of_pos hε0,
      ← ENNReal.ofReal_mul hcL.le]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    rw [mul_one_div, lt_div_iff₀ hε0]
    linarith
  calc
    (quantumSampleComplexity orthDomain_norm trivialOppositeClass ε (1 / 100) : ℝ≥0∞) ≤ 1 := hq_le
    _ < ENNReal.ofReal cL * ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε) := hlt
    _ ≤ ENNReal.ofReal cL *
          ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε +
            ENNReal.ofReal (Real.log (1 / (1 / 100))) *
              ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
                (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity trivialOppositeClass))) :=
      mul_le_mul_right (le_self_add) _

/-! ### Proposition 2 (`main.tex:157-191`): Tight `Θ` bound for `C = 2^{{|ψ₁⟩, |ψ₂⟩}}` -/

/-- **Proposition 2 upper bound (`main.tex:166-191`)**: on `X = {ψ₁, ψ₂}` with `|⟨ψ₁ | ψ₂⟩|^2 < 1`
and `C = 2^X`, the explicit two-stage Helstrom learner achieves `(ε, δ)`-PAC learning with
`t = max ⌈ln(4 / δ) / ε⌉₊ ⌈ln(2 / δ) / (-ln F)⌉₊` samples (or `max ⌈ln(4 / δ) / ε⌉₊ 1` if `F = 0`).
-/
theorem proposition_two_state_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ₁ ψ₂ : EuclideanSpace ℂ ι} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (hF_lt : ‖inner ℂ ψ₁ ψ₂‖ ^ 2 < 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {t : ℕ} (ht_pos : 1 ≤ t)
    (ht_eps : Real.log (4 / δ) / ε ≤ (t : ℝ))
    (ht_fid : 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2 →
      Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) ≤ (t : ℝ)) :
    let X : Set (EuclideanSpace ℂ ι) := {ψ₁, ψ₂}
    let hX : ∀ ψ ∈ X, ‖ψ‖ = 1 := by rintro ψ (rfl | rfl) <;> assumption
    IsQuantumPACLearnerFor hX t ε δ Set.univ := by
  classical
  intro X hX
  have hψne : ψ₁ ≠ ψ₂ := by
    intro h; subst h
    have : ‖inner ℂ ψ₁ ψ₁‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ₁]; simp
    rw [this] at hF_lt; norm_num at hF_lt
  rw [isQuantumPACLearnerFor_iff]
  -- Conditional `t`-copy pure states for `c = [false, true]` and `c = [true, false]`.
  let φFT : (Fin t → Bool) → EuclideanSpace ℂ (Fin t → ι) := fun b =>
    WithLp.toLp 2 fun u => ∏ j : Fin t, (if b j then ψ₂ else ψ₁).ofLp (u j)
  let φTF : (Fin t → Bool) → EuclideanSpace ℂ (Fin t → ι) := fun b =>
    WithLp.toLp 2 fun u => ∏ j : Fin t, (if b j then ψ₁ else ψ₂).ofLp (u j)
  have hnorm_vec : ∀ (f : Fin t → EuclideanSpace ℂ ι), (∀ j, ‖f j‖ = 1) →
      ‖(WithLp.toLp 2 fun u : Fin t → ι => ∏ j : Fin t, (f j).ofLp (u j) :
          EuclideanSpace ℂ (Fin t → ι))‖ = 1 := by
    intro f hf
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    have hterm : ∀ u : Fin t → ι, ‖∏ j : Fin t, (f j).ofLp (u j)‖ ^ 2 =
        ∏ j : Fin t, ‖(f j).ofLp (u j)‖ ^ 2 := fun u => by rw [norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (j : Fin t) (i : ι) => ‖(f j).ofLp i‖ ^ 2)).symm]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← EuclideanSpace.norm_sq_eq, hf j, one_pow]
  have hφFT_norm : ∀ b, ‖φFT b‖ = 1 := fun b =>
    hnorm_vec _ fun j => by split_ifs <;> assumption
  have hφTF_norm : ∀ b, ‖φTF b‖ = 1 := fun b =>
    hnorm_vec _ fun j => by split_ifs <;> assumption
  have hinner_φ : ∀ b : Fin t → Bool,
      ‖inner ℂ (φFT b) (φTF b)‖ ^ 2 = (‖inner ℂ ψ₁ ψ₂‖ ^ 2) ^ t := by
    intro b
    have heq : inner ℂ (φFT b) (φTF b) =
        ∏ j : Fin t, inner ℂ (if b j then ψ₂ else ψ₁) (if b j then ψ₁ else ψ₂) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ u : Fin t → ι,
          inner ℂ ((φFT b).ofLp u) ((φTF b).ofLp u) =
            ∏ j : Fin t, ((if b j then ψ₁ else ψ₂).ofLp (u j) *
              (starRingEnd ℂ) ((if b j then ψ₂ else ψ₁).ofLp (u j))) := fun u => by
        simp only [φFT, φTF, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [(Fintype.prod_sum (fun (j : Fin t) (i : ι) =>
        (if b j then ψ₁ else ψ₂).ofLp i *
          (starRingEnd ℂ) ((if b j then ψ₂ else ψ₁).ofLp i))).symm]
      refine Finset.prod_congr rfl fun j _ => by rw [PiLp.inner_apply]; rfl
    rw [heq, norm_prod, ← Finset.prod_pow]
    have hfac : ∀ j : Fin t,
        ‖inner ℂ (if b j then ψ₂ else ψ₁) (if b j then ψ₁ else ψ₂)‖ ^ 2 =
          ‖inner ℂ ψ₁ ψ₂‖ ^ 2 := fun j => by
      cases b j <;> simp [norm_inner_symm]
    simp [hfac]
  -- Define block-diagonal POVM on `Fin t → ι × Bool` with outcomes `Bool × Bool`:
  -- `(false, false)` = all labels `false`; `(true, true)` = all labels `true`;
  -- `(false, true)` / `(true, false)` = Helstrom measurement on mixed label strings `b`.
  let emb : (Fin t → ι) × (Fin t → Bool) ≃ (Fin t → ι × Bool) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun u => (fun j => (u j).1, fun j => (u j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let blockMat : (Fin t → Bool) → Matrix (Fin t → ι) (Fin t → ι) ℂ →
      Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ := fun b A u v =>
    if (fun j => (u j).2) = b ∧ (fun j => (v j).2) = b then A (fun j => (u j).1) (fun j => (v j).1)
    else 0
  have hblock_psd : ∀ (b : Fin t → Bool) {A : Matrix (Fin t → ι) (Fin t → ι) ℂ},
      A.PosSemidef → (blockMat b A).PosSemidef := by
    intro b A hA
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    let B' : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ := fun u v =>
      if (fun j => (u j).2) = b ∧ (fun j => (v j).2) = b then
        B (fun j => (u j).1) (fun j => (v j).1)
      else 0
    have hEq : blockMat b A = B'ᴴ * B' := by
      ext u v
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      dsimp only [blockMat, B']
      by_cases huv : (fun j => (u j).2) = b ∧ (fun j => (v j).2) = b
      · rw [ite_eq_left huv]
        rw [← emb.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b]
        · simp only [emb, Equiv.coe_fn_mk, huv.1, huv.2, and_self, ite_true]
          have hEntry := congrFun (congrFun hB (fun j => (u j).1)) (fun j => (v j).1)
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply] using hEntry
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [emb, hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hu : (fun j => (u j).2) = b
        · have hv : (fun j => (v j).2) ≠ b := fun h => huv ⟨hu, h⟩
          simp [hv]
        · rw [ite_eq_right (fun h => hu h.2), star_zero, zero_mul]
    rw [hEq]
    exact posSemidef_conjTranspose_mul_self B'
  let hΔ : ∀ b : Fin t → Bool, (pureState (φFT b) - pureState (φTF b)).IsHermitian := fun b =>
    (posSemidef_pureState (φFT b)).isHermitian.sub (posSemidef_pureState (φTF b)).isHermitian
  let eff_b : (Fin t → Bool) → Bool × Bool → Matrix (Fin t → ι) (Fin t → ι) ℂ := fun b o =>
    if b = fun _ => false then if o = (false, false) then 1 else 0
    else if b = fun _ => true then if o = (true, true) then 1 else 0
    else match o with
      | (false, true) => (helstromPOVM (hΔ b)).effect false
      | (true, false) => (helstromPOVM (hΔ b)).effect true
      | _ => 0
  have heff_b_psd : ∀ b o, (eff_b b o).PosSemidef := by
    intro b o
    dsimp only [eff_b]
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
    · exact PosSemidef.one
    · exact PosSemidef.zero
    · cases o with
      | mk a c =>
        cases a <;> cases c
        · exact PosSemidef.zero
        · exact (helstromPOVM (hΔ b)).posSemidef false
        · exact (helstromPOVM (hΔ b)).posSemidef true
        · exact PosSemidef.zero
  have heff_b_sum : ∀ b, ∑ o : Bool × Bool, eff_b b o = 1 := by
    intro b
    have hne_ft : (fun _ : Fin t => true) ≠ (fun _ : Fin t => false) := fun h => by
      have := congrFun h ⟨0, ht_pos⟩; cases this
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    by_cases hb0 : b = fun _ => false
    · simp [eff_b, hb0]
    · by_cases hb1 : b = fun _ => true
      · simp [eff_b, hb1, hne_ft]
      · simp only [eff_b, ite_eq_right hb0, ite_eq_right hb1, add_zero, zero_add]
        have hsum := (helstromPOVM (hΔ b)).sum_effect
        rw [Fintype.sum_bool] at hsum
        exact hsum
  let M : POVM (Bool × Bool) (Fin t → ι × Bool) :=
    { effect := fun o => ∑ b : Fin t → Bool, blockMat b (eff_b b o)
      posSemidef := fun o => posSemidef_sum _ fun b _ => hblock_psd b (heff_b_psd b o)
      sum_effect := by
        rw [Finset.sum_comm]
        have h1 : ∀ b : Fin t → Bool,
            ∑ o : Bool × Bool, blockMat b (eff_b b o) = blockMat b 1 := fun b => by
          ext u v
          rw [Matrix.sum_apply]
          dsimp only [blockMat]
          split_ifs
          · rw [← Matrix.sum_apply, heff_b_sum b]
          · simp
        simp_rw [h1]
        ext u v
        rw [Matrix.sum_apply]
        dsimp only [blockMat]
        rw [Matrix.one_apply]
        by_cases h2 : (fun j => (u j).2) = (fun j => (v j).2)
        · rw [Finset.sum_eq_single (fun j => (u j).2)]
          · simp only [h2, and_self, ite_true]
            by_cases huv : u = v
            · subst huv; simp
            · have h1ne : (fun j => (u j).1) ≠ (fun j => (v j).1) := fun h1eq =>
                huv (funext fun j => Prod.ext (congrFun h1eq j) (congrFun h2 j))
              simp [huv, h1ne]
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Matrix.one_apply_ne (fun huv : u = v => h2 (by subst huv; rfl))]
          refine Finset.sum_eq_zero fun b _ => ?_
          have : ¬ ((fun j => (u j).2) = b ∧ (fun j => (v j).2) = b) := fun ⟨h1, h2'⟩ =>
            h2 (h1.trans h2'.symm)
          simp [this] }
  let decode : Bool × Bool → X → Bool := fun o x => if x.1 = ψ₁ then o.1 else o.2
  let L := QuantumLearner.ofPOVM M decode
  refine ⟨L, fun D c _ => ?_⟩
  let x₁ : X := ⟨ψ₁, Or.inl rfl⟩
  let x₂ : X := ⟨ψ₂, Or.inr rfl⟩
  have hxne : x₁ ≠ x₂ := fun h => hψne (congrArg Subtype.val h)
  have hsupp : D.supp ⊆ {x₁, x₂} := by
    intro x _
    have hx := x.2
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
  set p₁ := D.prob x₁
  set p₂ := D.prob x₂
  have hp1_nn : 0 ≤ p₁ := D.prob_nonneg x₁
  have hp2_nn : 0 ≤ p₂ := D.prob_nonneg x₂
  have hp_sum : p₁ + p₂ = 1 := by
    have h1 := D.sum_prob
    rw [Finset.sum_subset hsupp (fun x _ hx => D.prob_eq_zero_of_notMem_supp hx),
      Finset.sum_pair hxne] at h1
    exact h1
  -- Compute `M.densityProb (matrixTensorPower t (exampleState D c)) o` for every `c` and `o`.
  have hρ := isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c)
  refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M decode hρ
    {ω : Bool × Bool | ε < D.conceptDist (decode ω) c})).trans ?_
  have hsum_fail : ∑ o ∈ ({ω : Bool × Bool | ε < D.conceptDist (decode ω) c}).toFinite.toFinset,
      M.densityProb (matrixTensorPower t (exampleState D c)) o =
      ∑ o : Bool × Bool, if ε < D.conceptDist (decode o) c
        then M.densityProb (matrixTensorPower t (exampleState D c)) o else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext o; simp) fun _ _ => rfl
  rw [hsum_fail]
  -- Helper: compute `trace (blockMat b A * matrixTensorPower t (exampleState D c))`.
  have hblock_tr : ∀ (b : Fin t → Bool) (A : Matrix (Fin t → ι) (Fin t → ι) ℂ),
      (blockMat b A * matrixTensorPower t (exampleState D c)).trace =
        (A * (Matrix.of fun u v : Fin t → ι =>
          ∏ j : Fin t, labelBlock D c (b j) (u j) (v j))).trace := by
    intro b A
    rw [Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    dsimp only [blockMat]
    rw [← emb.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← emb.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp only [emb, Equiv.coe_fn_mk, and_self, ite_true, Matrix.of_apply,
          matrixTensorPower_apply]
        congr 1
        refine Finset.prod_congr rfl fun j _ => by rw [exampleState_apply, ite_eq_left rfl]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun v _ => by simp [emb, hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [emb, hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Case split on the 4 possible values of `(c x₁, c x₂)`.
  have hdist_o : ∀ o : Bool × Bool, D.conceptDist (decode o) c =
      (if o.1 ≠ c x₁ then p₁ else 0) + (if o.2 ≠ c x₂ then p₂ else 0) := fun o => by
    rw [D.conceptDist_eq_sum_of_subset hsupp, Finset.sum_pair hxne]
    simp [decode, x₁, x₂, hψne.symm, p₁, p₂]
  have hlabel_eq : ∀ b : Bool, labelBlock D c b =
      (if c x₁ = b then p₁ • pureState ψ₁ else 0) +
      (if c x₂ = b then p₂ • pureState ψ₂ else 0) := fun b => by
    rw [labelBlock_eq_sum]
    have hsub := Finset.sum_subset hsupp
      (f := fun x : X => if c x = b then D.prob x • pureState x.1 else 0)
      (fun x _ hx => by rw [D.prob_eq_zero_of_notMem_supp hx, zero_smul]; split_ifs <;> rfl)
    rw [hsub, Finset.sum_pair hxne]
  -- Helper: bound for the constant-concept cases `c x₁ = c x₂`.
  have hconst_case : ∀ b₀ : Bool, c x₁ = b₀ → c x₂ = b₀ →
      (∑ o : Bool × Bool, if ε < D.conceptDist (decode o) c
        then M.densityProb (matrixTensorPower t (exampleState D c)) o else 0) ≤ δ := by
    intro b₀ hc1 hc2
    have hzero : ∀ o : Bool × Bool, o ≠ (b₀, b₀) →
        M.densityProb (matrixTensorPower t (exampleState D c)) o = 0 := by
      intro o ho
      simp only [POVM.densityProb, M, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hblock_tr]
      by_cases hb : b = fun _ => b₀
      · subst hb
        have heff0 : eff_b (fun _ => b₀) o = 0 := by
          cases b₀
          · simp [eff_b, ho]
          · have hne_ft : (fun _ : Fin t => true) ≠ (fun _ : Fin t => false) := fun h => by
              have := congrFun h ⟨0, ht_pos⟩; cases this
            simp [eff_b, hne_ft, ho]
        rw [heff0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      · have hex : ∃ j : Fin t, b j ≠ b₀ := by
          by_contra hall; push Not at hall; exact hb (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        have hmat0 : (Matrix.of fun u v : Fin t → ι =>
            ∏ j : Fin t, labelBlock D c (b j) (u j) (v j)) = 0 := by
          ext u v
          simp only [Matrix.of_apply, Matrix.zero_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [hlabel_eq (b j₀), hc1, hc2, ite_eq_right hj₀.symm, ite_eq_right hj₀.symm, add_zero]
          rfl
        rw [hmat0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hsum0 : (∑ o : Bool × Bool, if ε < D.conceptDist (decode o) c
        then M.densityProb (matrixTensorPower t (exampleState D c)) o else 0) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      by_cases ho : o = (b₀, b₀)
      · subst ho
        have hd0 : D.conceptDist (decode (b₀, b₀)) c = 0 := by
          rw [hdist_o, hc1, hc2]; simp
        simp [hd0, not_lt.mpr hε0.le]
      · simp [hzero o ho]
    rw [hsum0]; exact hδ0.le
  -- Helper: bound for the two opposite-concept cases `(false, true)` and `(true, false)`.
  have hexp_eps : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ε < p → (1 - p) ^ t ≤ δ / 4 := by
    intro p hp0 hp1 hgt
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow : (1 - p) ^ t ≤ Real.exp (-(p * (t : ℝ))) := by
      calc
        (1 - p) ^ t ≤ (Real.exp (-p)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
        _ = Real.exp (-(p * (t : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    have hlog : Real.log (4 / δ) ≤ p * (t : ℝ) := by
      have h1' : Real.log (4 / δ) ≤ ε * (t : ℝ) :=
        (div_le_iff₀ hε0).mp ht_eps |> fun h => by linarith
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    calc
      (1 - p) ^ t ≤ Real.exp (-(p * (t : ℝ))) := hpow
      _ ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hFpow : (‖inner ℂ ψ₁ ψ₂‖ ^ 2) ^ t ≤ δ / 2 := by
    by_cases hFpos : 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2
    · have hneg_pos : 0 < -Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2) :=
        neg_pos.mpr (Real.log_neg hFpos hF_lt)
      have hmul : Real.log (2 / δ) ≤ (t : ℝ) * (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) :=
        (div_le_iff₀ hneg_pos).mp (ht_fid hFpos)
      have hlog : Real.log ((‖inner ℂ ψ₁ ψ₂‖ ^ 2) ^ t) ≤ Real.log (δ / 2) := by
        rw [Real.log_pow, show Real.log (δ / 2) = -Real.log (2 / δ) by
          rw [← Real.log_inv, inv_div]]
        linarith
      exact (Real.log_le_log_iff (pow_pos hFpos t) (by positivity)).mp hlog
    · have hF0 : ‖inner ℂ ψ₁ ψ₂‖ ^ 2 = 0 := le_antisymm (not_lt.mp hFpos) (sq_nonneg _)
      rw [hF0, zero_pow (by omega)]
      positivity
  have hhel_err : ∀ b : Fin t → Bool,
      (helstromPOVM (hΔ b)).densityProb (pureState (φFT b)) true ≤ δ / 2 ∧
      (helstromPOVM (hΔ b)).densityProb (pureState (φTF b)) false ≤ δ / 2 := by
    intro b
    have hFT := isDensityMatrix_pureState (hφFT_norm b)
    have hTF := isDensityMatrix_pureState (hφTF_norm b)
    set H := helstromPOVM (hΔ b)
    have hsuc := helstromPOVM_success hFT hTF
    dsimp only at hsuc
    rw [traceDistance_pureState (hφFT_norm b) (hφTF_norm b), hinner_φ b] at hsuc
    have hsum1 : H.densityProb (pureState (φFT b)) false +
        H.densityProb (pureState (φFT b)) true = 1 := by
      have h := H.sum_densityProb (pureState (φFT b))
      rw [Fintype.sum_bool, hFT.trace_eq_one, Complex.one_re] at h; linarith
    have hsum2 : H.densityProb (pureState (φTF b)) false +
        H.densityProb (pureState (φTF b)) true = 1 := by
      have h := H.sum_densityProb (pureState (φTF b))
      rw [Fintype.sum_bool, hTF.trace_eq_one, Complex.one_re] at h; linarith
    have hnn1 := H.densityProb_nonneg hFT.posSemidef true
    have hnn2 := H.densityProb_nonneg hTF.posSemidef false
    set q := (‖inner ℂ ψ₁ ψ₂‖ ^ 2) ^ t
    have hq0 : 0 ≤ q := pow_nonneg (sq_nonneg _) t
    have hq1 : q ≤ 1 := pow_le_one₀ (sq_nonneg _) hF_lt.le
    have hsqrt_ge : 1 - q ≤ Real.sqrt (1 - q) := by
      have h0 : 0 ≤ 1 - q := by linarith
      have hle1 : 1 - q ≤ 1 := by linarith
      conv_lhs => rw [← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt (by nlinarith)
    -- `err₁ + err₂ = 1 - √(1 - q) ≤ q ≤ δ / 2`.
    constructor <;> linarith
  -- Evaluate `block` traces in the two opposite cases.
  cases hc1 : c x₁ <;> cases hc2 : c x₂
  · exact hconst_case false hc1 hc2
  · -- `c = (false, true)`: `labelBlock false = p₁ |ψ₁⟩⟨ψ₁|`, `labelBlock true = p₂ |ψ₂⟩⟨ψ₂|`.
    have hmat_b : ∀ b : Fin t → Bool,
        (Matrix.of fun u v : Fin t → ι =>
          ∏ j : Fin t, labelBlock D c (b j) (u j) (v j)) =
          (∏ j : Fin t, if b j then p₂ else p₁) • pureState (φFT b) := fun b => by
      ext u v
      simp only [Matrix.of_apply, Matrix.smul_apply, pureState_apply, φFT, Complex.real_smul,
        star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hlabel_eq (b j), hc1, hc2]
      cases b j <;> simp [pureState_apply, Complex.real_smul]
    have hprob_o : ∀ o : Bool × Bool,
        M.densityProb (matrixTensorPower t (exampleState D c)) o =
          ∑ b : Fin t → Bool, (∏ j : Fin t, if b j then p₂ else p₁) *
            (eff_b b o * pureState (φFT b)).trace.re := fun o => by
      simp only [POVM.densityProb, M, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hblock_tr, hmat_b b, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    have hne_ft : (fun _ : Fin t => true) ≠ (fun _ : Fin t => false) := fun h => by
      have := congrFun h ⟨0, ht_pos⟩; cases this
    have hFF : M.densityProb (matrixTensorPower t (exampleState D c)) (false, false) = p₁ ^ t := by
      rw [hprob_o, Finset.sum_eq_single (fun _ => false)]
      · simp [eff_b, (isDensityMatrix_pureState (hφFT_norm _)).trace_eq_one]
      · intro b _ hb
        dsimp only [eff_b]
        rw [ite_eq_right hb]
        by_cases hbt : b = fun _ => true <;> simp [hbt]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hTT : M.densityProb (matrixTensorPower t (exampleState D c)) (true, true) = p₂ ^ t := by
      rw [hprob_o, Finset.sum_eq_single (fun _ => true)]
      · simp [eff_b, hne_ft, (isDensityMatrix_pureState (hφFT_norm _)).trace_eq_one]
      · intro b _ hb
        dsimp only [eff_b]
        by_cases hbf : b = fun _ => false <;> simp [hb, hbf]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hTF : M.densityProb (matrixTensorPower t (exampleState D c)) (true, false) ≤ δ / 2 := by
      rw [hprob_o]
      have hterm_le : ∀ b : Fin t → Bool,
          (∏ j : Fin t, if b j then p₂ else p₁) *
            (eff_b b (true, false) * pureState (φFT b)).trace.re ≤
            (∏ j : Fin t, if b j then p₂ else p₁) * (δ / 2) := fun b => by
        have hw : 0 ≤ ∏ j : Fin t, if b j then p₂ else p₁ :=
          Finset.prod_nonneg fun j _ => by split_ifs <;> assumption
        refine mul_le_mul_of_nonneg_left ?_ hw
        dsimp only [eff_b]
        by_cases hb0 : b = fun _ => false
        · rw [ite_eq_left hb0]; simp [show (0 : ℝ) ≤ δ / 2 by positivity]
        · rw [ite_eq_right hb0]
          by_cases hb1 : b = fun _ => true
          · rw [ite_eq_left hb1]; simp [show (0 : ℝ) ≤ δ / 2 by positivity]
          · rw [ite_eq_right hb1]; exact (hhel_err b).1
      calc
        _ ≤ ∑ b : Fin t → Bool, (∏ j : Fin t, if b j then p₂ else p₁) * (δ / 2) :=
          Finset.sum_le_sum fun b _ => hterm_le b
        _ = (∑ b : Fin t → Bool, ∏ j : Fin t, if b j then p₂ else p₁) * (δ / 2) :=
          (Finset.sum_mul ..).symm
        _ = 1 * (δ / 2) := by
          rw [(Fintype.prod_sum (fun (_ : Fin t) (x : Bool) => if x then p₂ else p₁)).symm]
          simp [hp_sum, add_comm]
        _ = δ / 2 := one_mul _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hdist_o, hc1, hc2, ne_eq, not_true_eq_false, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ite_true, zero_add, add_zero,
      hFF, hTT]
    have h0 : ¬ ε < (0 : ℝ) := not_lt.mpr hε0.le
    simp only [ite_eq_right h0, zero_add]
    have hterm1 : (if ε < p₂ then p₁ ^ t else 0) ≤ δ / 4 := by
      split_ifs with hlt
      · rw [show p₁ = 1 - p₂ by linarith]; exact hexp_eps hp2_nn (by linarith) hlt
      · positivity
    have hterm2 : (if ε < p₁ then p₂ ^ t else 0) ≤ δ / 4 := by
      split_ifs with hlt
      · rw [show p₂ = 1 - p₁ by linarith]; exact hexp_eps hp1_nn (by linarith) hlt
      · positivity
    have hterm3 : (if ε < p₁ + p₂ then M.densityProb (matrixTensorPower t (exampleState D c))
        (true, false) else 0) ≤ δ / 2 := by
      split_ifs
      · exact hTF
      · positivity
    linarith
  · -- `c = (true, false)`: symmetric!
    have hmat_b : ∀ b : Fin t → Bool,
        (Matrix.of fun u v : Fin t → ι =>
          ∏ j : Fin t, labelBlock D c (b j) (u j) (v j)) =
          (∏ j : Fin t, if b j then p₁ else p₂) • pureState (φTF b) := fun b => by
      ext u v
      simp only [Matrix.of_apply, Matrix.smul_apply, pureState_apply, φTF, Complex.real_smul,
        star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hlabel_eq (b j), hc1, hc2]
      cases b j <;> simp [pureState_apply, Complex.real_smul]
    have hprob_o : ∀ o : Bool × Bool,
        M.densityProb (matrixTensorPower t (exampleState D c)) o =
          ∑ b : Fin t → Bool, (∏ j : Fin t, if b j then p₁ else p₂) *
            (eff_b b o * pureState (φTF b)).trace.re := fun o => by
      simp only [POVM.densityProb, M, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hblock_tr, hmat_b b, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    have hne_ft : (fun _ : Fin t => true) ≠ (fun _ : Fin t => false) := fun h => by
      have := congrFun h ⟨0, ht_pos⟩; cases this
    have hFF : M.densityProb (matrixTensorPower t (exampleState D c)) (false, false) = p₂ ^ t := by
      rw [hprob_o, Finset.sum_eq_single (fun _ => false)]
      · simp [eff_b, (isDensityMatrix_pureState (hφTF_norm _)).trace_eq_one]
      · intro b _ hb
        dsimp only [eff_b]
        rw [ite_eq_right hb]
        by_cases hbt : b = fun _ => true <;> simp [hbt]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hTT : M.densityProb (matrixTensorPower t (exampleState D c)) (true, true) = p₁ ^ t := by
      rw [hprob_o, Finset.sum_eq_single (fun _ => true)]
      · simp [eff_b, hne_ft, (isDensityMatrix_pureState (hφTF_norm _)).trace_eq_one]
      · intro b _ hb
        dsimp only [eff_b]
        by_cases hbf : b = fun _ => false <;> simp [hb, hbf]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hFT : M.densityProb (matrixTensorPower t (exampleState D c)) (false, true) ≤ δ / 2 := by
      rw [hprob_o]
      have hterm_le : ∀ b : Fin t → Bool,
          (∏ j : Fin t, if b j then p₁ else p₂) *
            (eff_b b (false, true) * pureState (φTF b)).trace.re ≤
            (∏ j : Fin t, if b j then p₁ else p₂) * (δ / 2) := fun b => by
        have hw : 0 ≤ ∏ j : Fin t, if b j then p₁ else p₂ :=
          Finset.prod_nonneg fun j _ => by split_ifs <;> assumption
        refine mul_le_mul_of_nonneg_left ?_ hw
        dsimp only [eff_b]
        by_cases hb0 : b = fun _ => false
        · rw [ite_eq_left hb0]; simp [show (0 : ℝ) ≤ δ / 2 by positivity]
        · rw [ite_eq_right hb0]
          by_cases hb1 : b = fun _ => true
          · rw [ite_eq_left hb1]; simp [show (0 : ℝ) ≤ δ / 2 by positivity]
          · rw [ite_eq_right hb1]; exact (hhel_err b).2
      calc
        _ ≤ ∑ b : Fin t → Bool, (∏ j : Fin t, if b j then p₁ else p₂) * (δ / 2) :=
          Finset.sum_le_sum fun b _ => hterm_le b
        _ = (∑ b : Fin t → Bool, ∏ j : Fin t, if b j then p₁ else p₂) * (δ / 2) :=
          (Finset.sum_mul ..).symm
        _ = 1 * (δ / 2) := by
          rw [(Fintype.prod_sum (fun (_ : Fin t) (x : Bool) => if x then p₁ else p₂)).symm]
          simp [hp_sum]
        _ = δ / 2 := one_mul _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hdist_o, hc1, hc2, ne_eq, not_true_eq_false, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ite_true, zero_add, add_zero,
      hFF, hTT]
    have h0 : ¬ ε < (0 : ℝ) := not_lt.mpr hε0.le
    simp only [ite_eq_right h0, add_zero]
    have hterm1 : (if ε < p₁ then p₂ ^ t else 0) ≤ δ / 4 := by
      split_ifs with hlt
      · rw [show p₂ = 1 - p₁ by linarith]; exact hexp_eps hp1_nn (by linarith) hlt
      · positivity
    have hterm2 : (if ε < p₂ then p₁ ^ t else 0) ≤ δ / 4 := by
      split_ifs with hlt
      · rw [show p₁ = 1 - p₂ by linarith]; exact hexp_eps hp2_nn (by linarith) hlt
      · positivity
    have hterm3 : (if ε < p₁ + p₂ then M.densityProb (matrixTensorPower t (exampleState D c))
        (false, true) else 0) ≤ δ / 2 := by
      split_ifs
      · exact hFT
      · positivity
    linarith
  · exact hconst_case true hc1 hc2

/-- **Proposition 2 (`main.tex:157-163`)**: for `X = {ψ₁, ψ₂}` with `|⟨ψ₁ | ψ₂⟩|^2 < 1` and
`C = 2^X`, `evcDim C = 2`, `maxOppositeFidelity C = |⟨ψ₁ | ψ₂⟩|^2`, and the quantum sample
complexity satisfies the matching `Θ(ln(1 / δ) (1 / ε + 1 / (-ln F)))` two-sided bound for
`0 < ε ≤ 1 / 8` and `0 < δ ≤ 1 / 100`. -/
theorem proposition_two_state_sample_complexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ₁ ψ₂ : EuclideanSpace ℂ ι} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (hF_lt : ‖inner ℂ ψ₁ ψ₂‖ ^ 2 < 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    let X : Set (EuclideanSpace ℂ ι) := {ψ₁, ψ₂}
    let hX : ∀ ψ ∈ X, ‖ψ‖ = 1 := by rintro ψ (rfl | rfl) <;> assumption
    let C : ConceptClass X Bool := Set.univ
    evcDim C = 2 ∧
    maxOppositeFidelity C = ‖inner ℂ ψ₁ ψ₂‖ ^ 2 ∧
    ENNReal.ofReal (1 / 256) *
      (ENNReal.ofReal (Real.log (1 / δ)) *
        ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
          (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) ∧
    (quantumSampleComplexity hX C ε δ : ℝ≥0∞) ≤
      ENNReal.ofReal 4 *
        (ENNReal.ofReal (Real.log (1 / δ)) *
          ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
            (1 : ℝ≥0∞) / negLogENNReal (maxOppositeFidelity C))) := by
  classical
  intro X hX C
  have hψne : ψ₁ ≠ ψ₂ := by
    intro h; subst h
    have : ‖inner ℂ ψ₁ ψ₁‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ₁]; simp
    rw [this] at hF_lt; norm_num at hF_lt
  let x₁ : X := ⟨ψ₁, Or.inl rfl⟩
  let x₂ : X := ⟨ψ₂, Or.inr rfl⟩
  have hxne : x₁ ≠ x₂ := fun h => hψne (congrArg Subtype.val h)
  have hevc : evcDim C = 2 := by
    refine le_antisymm ?_ ?_
    · refine evcDim_le_iff.mpr fun W _ => ?_
      have hsub : W ⊆ {x₁, x₂} := by
        intro x _
        have hx := x.2
        simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp [hxne]))
    · refine le_trans ?_ (SetShatters.card_le_evcDim (W := {x₁, x₂}) ?_)
      · simp [hxne]
      · intro T hT
        refine ⟨fun x => decide (x ∈ T), Set.mem_univ _, Set.ext fun x => ?_⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
          Finset.mem_coe]
        exact ⟨fun h => h.1, fun hx => ⟨hx, hT hx⟩⟩
  have hF_eq : maxOppositeFidelity C = ‖inner ℂ ψ₁ ψ₂‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine maxOppositeFidelity_le_of_forall (sq_nonneg _) fun a b hab => ?_
      obtain ⟨c, -, c', -, hc1, hc2, hc3, hc4⟩ := isOppositePair_iff.mp hab
      have hab_ne : a ≠ b := fun h => by rw [h, hc3] at hc1; cases hc1
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hab_ne
      · rw [ha, hb]
      · rw [ha, hb, norm_inner_symm]
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hab_ne
    · refine le_maxOppositeFidelity hX (ψ := x₁) (ψ' := x₂) ?_
      rw [isOppositePair_iff]
      refine ⟨fun x => decide (x = x₁), Set.mem_univ _, fun x => decide (x = x₂), Set.mem_univ _,
        by simp, by simp, by simp [hxne.symm], by simp [hxne]⟩
  refine ⟨hevc, hF_eq, ?_, ?_⟩
  · have hlb := proposition_first_lower_bound_of_two_le_evcDim (hX := hX) (by rw [hevc])
      hε0 hε_le hδ0 hδ_le
    exact (mul_le_mul_right le_add_self _).trans hlb
  · -- Upper bound via `proposition_two_state_upper_bound`.
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc
          (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
    have h100 : (4 : ℝ) ≤ Real.log (1 / δ) :=
      four_le_log_100.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
    have hlog4d : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ) := by
      rw [show (4 : ℝ) / δ = 4 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hlog2d : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) :=
      (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hlog4d
    let B : ℝ := Real.log (4 / δ) / ε +
      if 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2 then Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) else 0
    let t : ℕ := ⌈B⌉₊
    have hB_ge1 : (1 : ℝ) ≤ B := by
      have h1 : (4 : ℝ) ≤ Real.log (4 / δ) := by
        calc
          (4 : ℝ) ≤ Real.log (1 / δ) := h100
          _ ≤ Real.log (4 / δ) := Real.log_le_log (by positivity) (by gcongr; norm_num)
      have h2 : (1 : ℝ) ≤ Real.log (4 / δ) / ε := by
        rw [one_le_div hε0]; linarith
      have h3 : 0 ≤ if 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2
          then Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) else 0 := by
        split_ifs with hFpos
        · have hneg : 0 < -Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2) := neg_pos.mpr (Real.log_neg hFpos hF_lt)
          have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
          exact div_nonneg hlog2 hneg.le
        · exact le_rfl
      dsimp only [B]
      linarith
    have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : B ≤ (t : ℝ) := Nat.le_ceil B
      rw [h0] at hle; simp at hle; linarith)
    have ht_eps : Real.log (4 / δ) / ε ≤ (t : ℝ) := by
      have h3 : 0 ≤ if 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2
          then Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) else 0 := by
        split_ifs with hFpos
        · have hneg : 0 < -Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2) := neg_pos.mpr (Real.log_neg hFpos hF_lt)
          have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
          exact div_nonneg hlog2 hneg.le
        · exact le_rfl
      exact (le_add_of_nonneg_right h3).trans (Nat.le_ceil B)
    have ht_fid : 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2 →
        Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) ≤ (t : ℝ) := fun hFpos => by
      have h1 : 0 ≤ Real.log (4 / δ) / ε := by
        have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        positivity
      have h2 : Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) ≤ B := by
        dsimp only [B]; rw [ite_eq_left hFpos]; linarith
      exact h2.trans (Nat.le_ceil B)
    have hlearn := proposition_two_state_upper_bound hψ₁ hψ₂ hF_lt hε0 hδ0 (by linarith)
      ht_pos ht_eps ht_fid
    have hq_le : (quantumSampleComplexity hX C ε δ : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
      exact_mod_cast quantumSampleComplexity_le_of_isLearner hlearn
    refine hq_le.trans ?_
    have ht_le : (t : ℝ) ≤ 2 * B := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ B)
      linarith
    have h2B_le : (t : ℝ≥0∞) ≤ ENNReal.ofReal (2 * B) := by
      rw [← ENNReal.ofReal_natCast t]; exact ENNReal.ofReal_le_ofReal ht_le
    refine h2B_le.trans ?_
    rw [hF_eq]
    by_cases hFpos : 0 < ‖inner ℂ ψ₁ ψ₂‖ ^ 2
    · have hneg : 0 < -Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2) := neg_pos.mpr (Real.log_neg hFpos hF_lt)
      rw [negLogENNReal_pos hFpos]
      have hRHS : ENNReal.ofReal 4 * (ENNReal.ofReal (Real.log (1 / δ)) *
          ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
            (1 : ℝ≥0∞) / ENNReal.ofReal (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)))) =
          ENNReal.ofReal (4 * (Real.log (1 / δ) *
            (1 / ε + 1 / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2))))) := by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_div_of_pos hε0,
          ← ENNReal.ofReal_div_of_pos hneg,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      rw [hRHS]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]; rw [ite_eq_left hFpos]
      have h1 : Real.log (4 / δ) / ε ≤ 2 * Real.log (1 / δ) * (1 / ε) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hlog4d hε0.le
      have h2 : Real.log (2 / δ) / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2)) ≤
          2 * Real.log (1 / δ) * (1 / (-Real.log (‖inner ℂ ψ₁ ψ₂‖ ^ 2))) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hlog2d hneg.le
      linarith
    · have hF0 : ‖inner ℂ ψ₁ ψ₂‖ ^ 2 ≤ 0 := not_lt.mp hFpos
      rw [negLogENNReal_nonpos hF0, ENNReal.div_top, add_zero]
      have hRHS : ENNReal.ofReal 4 * (ENNReal.ofReal (Real.log (1 / δ)) *
          ((1 : ℝ≥0∞) / ENNReal.ofReal ε)) =
          ENNReal.ofReal (4 * (Real.log (1 / δ) * (1 / ε))) := by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_div_of_pos hε0,
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      rw [hRHS]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]; rw [ite_eq_right hFpos, add_zero]
      have h1 : Real.log (4 / δ) / ε ≤ 2 * Real.log (1 / δ) * (1 / ε) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hlog4d hε0.le
      linarith

end Papers.arxiv_2607_07572
