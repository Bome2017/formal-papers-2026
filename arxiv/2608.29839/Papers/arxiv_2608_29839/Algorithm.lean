module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Prabhat, Snigdha Thakur, Ankur Raina,
   "Ancilla-mediated fixed-point quantum search using Grover iterations", arXiv:2608.29839,
   https://arxiv.org/abs/2608.29839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29839.Analysis
public import Papers.arxiv_2608_29839.Operators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Correctness and Complexity of Algorithm 1

Connects the genuine bipartite Hilbert-space quantum execution of Algorithm 1 (`alg: FPS`,
Fig. 3 `fig:FPS`) to the Section 2 operator dynamics (`Operators.lean`) and Section 3 analytical
probability and query-complexity bounds (`Analysis.lean`) for Yash Prabhat, Snigdha Thakur, and
Ankur Raina, *Ancilla-mediated fixed-point quantum search using Grover iterations*
(`arXiv:2608.29839`).

## Main results

* `Papers.arxiv_2608_29839.algoBeforeCheckState_eq`, `algoSuccessBranch_eq`,
  `algoUnconvergedState_succ_eq`: exact closed-form subnormalized states throughout Algorithm 1.
* `Papers.arxiv_2608_29839.algoFirstSuccessProb_eq`, `algoCumSuccessProb_eq`,
  `algoExpectedQueries_eq`: exact agreement between the quantum-instrument probabilities/costs
  and the Section 3 analytical formulas (`eq: PSj`, `Eq: Pj`, Eq. (37)).
* `Papers.arxiv_2608_29839.algoSuccessBranch_solution_certainty`: zero false positives —
  measuring `|1_a⟩` at any check `j` collapses the data register onto solutions `S` with
  probability `1`.
* `Papers.arxiv_2608_29839.fixedPointSearch_general`: full headline theorem for arbitrary
  state-preparation unitary `P` and real-plane decomposition `P|x₀⟩ = cos θ |R⟩ + sin θ |S⟩`.
* `Papers.arxiv_2608_29839.fixedPointSearch_uniform`: full headline theorem for any uniform
  superposition over any finite search space `ι` and any nonempty `S ⊆ ι` (`1 ≤ M ≤ N`).
* `Papers.arxiv_2608_29839.fixedPointSearch_qubits`: concrete `n`-qubit headline theorem on
  `Cslib.Quantum.Qubits n` with `P = H^{⊗ n}`.
* `Papers.arxiv_2608_29839.fixedPointSearch_no_solution`: exact behavior and `O(√N)` exhaustion
  cost when `M = 0` (`S = ∅`, `main.tex:202–204`, Algorithm 1 line 570).
* `Papers.arxiv_2608_29839.fixedPointSearch_threeQubit_witness` and
  `twoCheckProb_sixState_sharp_witness`: non-degenerate concrete witnesses.
-/

public section

namespace Papers.arxiv_2608_29839

open Finset Complex
open Cslib.Quantum

section QuantumEvolutionHelpers

/-- Cumulative failure amplitude `∏_{m=0}^{j-1} (-cos(2^m θ))` entering check `j`. -/
noncomputable def failAmp (θ : ℝ) (j : ℕ) : ℂ :=
  ∏ m ∈ Finset.range j, -(Real.cos (checkAngle θ m) : ℂ)

private theorem failAmp_zero (θ : ℝ) : failAmp θ 0 = 1 := by
  simp [failAmp]

private theorem failAmp_succ (θ : ℝ) (j : ℕ) :
    failAmp θ (j + 1) = failAmp θ j * -(Real.cos (checkAngle θ j) : ℂ) := by
  simp [failAmp, Finset.prod_range_succ]

private theorem norm_failAmp_sq (θ : ℝ) (j : ℕ) :
    ‖failAmp θ j‖ ^ 2 = ∏ m ∈ Finset.range j, Real.cos (checkAngle θ m) ^ 2 := by
  rw [failAmp, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem ancillaProj_prodState_self {ι : Type*} (b : Bool) (v : EuclideanSpace ℂ ι) :
    ancillaProj b (prodState (ket b) v) = prodState (ket b) v := by
  ext ⟨c, x⟩
  by_cases h : c = b <;> simp [h]

private theorem ancillaProj_prodState_ne {ι : Type*} {b c : Bool} (hbc : b ≠ c)
    (v : EuclideanSpace ℂ ι) :
    ancillaProj b (prodState (ket c) v) = 0 := by
  ext ⟨d, x⟩
  by_cases hd : d = b
  · subst hd
    simp [hbc]
  · simp [hd]

private theorem dataLift_iterate_prodState {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (b : Bool) (v : EuclideanSpace ℂ ι) (k : ℕ) :
    (dataLift U)^[k] (prodState (ket b) v) = prodState (ket b) (U^[k] v) := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dataLift_prodState]

private theorem dataLift_iterate_smul {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (c : ℂ) (Ψ : EuclideanSpace ℂ (Bool × ι)) (k : ℕ) :
    (dataLift U)^[k] (c • Ψ) = c • (dataLift U)^[k] Ψ := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

end QuantumEvolutionHelpers

section QuantumEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ancillaProj_zero_state (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) {j : ℕ} (h : algoUnconvergedState P x₀ S j = 0) :
    algoUnconvergedState P x₀ S (j + 1) = 0 ∧ algoSuccessBranch P x₀ S j = 0 := by
  have hiter : ∀ k, (dataLift (groverOp P x₀ S))^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hbef : algoBeforeCheckState P x₀ S j = 0 := by
    rw [algoBeforeCheckState_eq_iterate, h, hiter]
  have hpost : algoPostFixedPointState P x₀ S j = 0 := by
    rw [algoPostFixedPointState_eq_apply, hbef, map_zero]
  exact ⟨by rw [algoUnconvergedState_succ, hpost, map_zero],
    by rw [algoSuccessBranch_eq_proj, hpost, map_zero]⟩

private theorem algo_evolution_pair {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoBeforeCheckState P x₀ S j =
        failAmp θ j • prodState (ket false) (angleState R S_vec (checkAngle θ j)) ∧
      algoUnconvergedState P x₀ S (j + 1) =
        failAmp θ (j + 1) • prodState (ket false) (angleState R S_vec (2 * θ)) := by
  induction j with
  | zero =>
    have hbef : algoBeforeCheckState P x₀ S 0 =
        failAmp θ 0 • prodState (ket false) (angleState R S_vec (checkAngle θ 0)) := by
      simp [algoBeforeCheckState_eq_iterate, failAmp_zero, hψ]
    refine ⟨hbef, ?_⟩
    rw [algoUnconvergedState_succ, algoPostFixedPointState_eq_apply, hbef, failAmp_zero, one_smul,
      fixedPointOp_prodState_angleState hR_supp hS_supp hR_norm hS_norm hψ,
      map_add, map_smul, map_smul, ancillaProj_prodState_self,
      ancillaProj_prodState_ne Bool.false_ne_true, smul_zero, add_zero, failAmp_succ,
      failAmp_zero, one_mul]
  | succ j ih =>
    have hpow_ge : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
    have hangle : 2 * θ + 2 * ((groverCount (j + 1) : ℕ) : ℝ) * θ = checkAngle θ (j + 1) := by
      rw [groverCount_succ, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        checkAngle_eq_mul, pow_succ']
      ring
    have hbef : algoBeforeCheckState P x₀ S (j + 1) =
        failAmp θ (j + 1) • prodState (ket false) (angleState R S_vec (checkAngle θ (j + 1))) := by
      rw [algoBeforeCheckState_eq_iterate, ih.2, dataLift_iterate_smul, dataLift_iterate_prodState,
        groverOp_iterate_angleState hR_supp hS_supp hR_norm hS_norm hψ, hangle]
    refine ⟨hbef, ?_⟩
    rw [algoUnconvergedState_succ, algoPostFixedPointState_eq_apply, hbef, map_smul,
      fixedPointOp_prodState_angleState hR_supp hS_supp hR_norm hS_norm hψ,
      map_smul, map_add, map_smul, map_smul, ancillaProj_prodState_self,
      ancillaProj_prodState_ne Bool.false_ne_true, smul_zero, add_zero, smul_smul,
      failAmp_succ (j := j + 1)]

/-- Exact subnormalized state entering the fixed-point check `F̂` at step `j` of Algorithm 1:
amplitude `failAmp θ j` times `|0_a⟩(cos(2^j θ)|R⟩ + sin(2^j θ)|S⟩)`. -/
theorem algoBeforeCheckState_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoBeforeCheckState P x₀ S j =
      failAmp θ j • prodState (ket false) (angleState R S_vec (checkAngle θ j)) :=
  (algo_evolution_pair hR_supp hS_supp hR_norm hS_norm hψ j).1

/-- Exact subnormalized reset state after failing check `j`:
`failAmp θ (j + 1) • |0_a⟩(cos(2θ)|R⟩ + sin(2θ)|S⟩)`. -/
theorem algoUnconvergedState_succ_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoUnconvergedState P x₀ S (j + 1) =
      failAmp θ (j + 1) • prodState (ket false) (angleState R S_vec (2 * θ)) :=
  (algo_evolution_pair hR_supp hS_supp hR_norm hS_norm hψ j).2

/-- Exact subnormalized state after applying `F̂` at check `j`. -/
theorem algoPostFixedPointState_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoPostFixedPointState P x₀ S j =
      failAmp θ (j + 1) • prodState (ket false) (angleState R S_vec (2 * θ)) +
        (failAmp θ j * (Real.sin (checkAngle θ j) : ℂ)) • prodState (ket true) S_vec := by
  rw [algoPostFixedPointState_eq_apply,
    algoBeforeCheckState_eq hR_supp hS_supp hR_norm hS_norm hψ j,
    map_smul, fixedPointOp_prodState_angleState hR_supp hS_supp hR_norm hS_norm hψ,
    smul_add, smul_smul, smul_smul, failAmp_succ]

/-- Exact subnormalized success branch `Π₁ F̂ (I_a ⊗ Ĝ)^{g_j} Ψ̃_j` at check `j`. -/
theorem algoSuccessBranch_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoSuccessBranch P x₀ S j =
      (failAmp θ j * (Real.sin (checkAngle θ j) : ℂ)) • prodState (ket true) S_vec := by
  rw [algoSuccessBranch_eq_proj,
    algoPostFixedPointState_eq hR_supp hS_supp hR_norm hS_norm hψ j,
    map_add, map_smul, map_smul, ancillaProj_prodState_ne Bool.false_ne_true.symm,
    ancillaProj_prodState_self, smul_zero, zero_add]

/-- Zero false positives at every check `j`: whenever the success branch is nonzero, the
post-measurement data state `postMeasure true (algoPostFixedPointState P x₀ S j)` yields a
marked solution in `S` with probability `1` (`main.tex:564–566`). -/
theorem algoSuccessBranch_solution_certainty {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) {j : ℕ}
    (hne : algoSuccessBranch P x₀ S j ≠ 0) :
    measureProb (postMeasure true (algoPostFixedPointState P x₀ S j)) S = 1 := by
  have hcond : condState true (algoPostFixedPointState P x₀ S j) =
      (failAmp θ j * (Real.sin (checkAngle θ j) : ℂ)) • S_vec := by
    rw [algoPostFixedPointState_eq hR_supp hS_supp hR_norm hS_norm hψ j,
      map_add, map_smul, map_smul, condState_prodState, condState_prodState]
    simp
  have hcond_ne : condState true (algoPostFixedPointState P x₀ S j) ≠ 0 := by
    intro h0
    apply hne
    rw [algoSuccessBranch_eq_proj, ancillaProj_eq_prodState_condState, h0]
    ext p
    simp
  have hpm_norm : ‖postMeasure true (algoPostFixedPointState P x₀ S j)‖ = 1 :=
    norm_postMeasure true _ hcond_ne
  have hcompl : measureProb (postMeasure true (algoPostFixedPointState P x₀ S j)) Sᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [postMeasure_def, hcond, PiLp.smul_apply, PiLp.smul_apply,
      hS_supp x (Finset.mem_compl.mp hx), smul_zero, smul_zero, norm_zero, zero_pow two_ne_zero]
  have htot := measureProb_compl (postMeasure true (algoPostFixedPointState P x₀ S j)) S
  rw [hcompl, hpm_norm, one_pow] at htot
  linarith

/-- Exact agreement of Algorithm 1's quantum first-convergence probability with Eq. (31)
(`eq: PSj`). -/
theorem algoFirstSuccessProb_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoFirstSuccessProb P x₀ S j = firstSuccessProb θ j := by
  rw [algoFirstSuccessProb_eq_norm_sq,
    algoSuccessBranch_eq hR_supp hS_supp hR_norm hS_norm hψ j,
    norm_smul, norm_prodState, norm_ket, hS_norm, one_mul, mul_one, norm_mul, mul_pow,
    norm_failAmp_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, firstSuccessProb_eq_mul,
    mul_comm]

/-- Exact agreement of Algorithm 1's quantum cumulative convergence probability with Eq. (32)
(`Eq: Pj`). -/
theorem algoCumSuccessProb_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoCumSuccessProb P x₀ S j = cumSuccessProb θ j := by
  rw [algoCumSuccessProb_eq_sum, cumSuccessProb_eq_sum]
  exact Finset.sum_congr rfl fun l _ ↦
    algoFirstSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ l

/-- Exact agreement of Algorithm 1's quantum expected query count with `expectedTotalQueries`. -/
theorem algoExpectedQueries_eq {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : ℕ) :
    algoExpectedQueries P x₀ S j = expectedTotalQueries θ j := by
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  rw [algoExpectedQueries_eq_sum, expectedTotalQueries_eq_add, expectedConvergedQueries_eq_sum,
    algoUnconvergedState_succ_eq hR_supp hS_supp hR_norm hS_norm hψ j,
    norm_smul, norm_prodState, norm_ket, norm_angleState hR_norm hS_norm hRS (2 * θ),
    one_mul, mul_one, norm_failAmp_sq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [algoFirstSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ l]

end QuantumEvolution

section BoundaryCases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When `S = ∅` (`M = 0`), the unconverged state at step `j` is `(-1)^j |0_a⟩ P̂|x₀⟩`,
so the success branch vanishes identically at every check. -/
theorem algo_empty_solution (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι) (j : ℕ) :
    algoUnconvergedState P x₀ ∅ j = ((-1 : ℂ) ^ j) • prodState (ket false) (P (ket x₀)) ∧
      algoSuccessBranch P x₀ ∅ j = 0 := by
  have hO : ∀ v, phaseOracle (∅ : Finset ι) v = v := fun v ↦
    phaseOracle_of_nonSolution (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
  have hG : groverOp P x₀ ∅ (P (ket x₀)) = P (ket x₀) := by
    rw [groverOp_apply, hO]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hG_iter : ∀ k, (groverOp P x₀ ∅)^[k] (P (ket x₀)) = P (ket x₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hG]
  have hF : fixedPointOp P x₀ ∅ (prodState (ket false) (P (ket x₀))) =
      -prodState (ket false) (P (ket x₀)) := by
    rw [fixedPointOp_apply,
      flagOp_prodState_nonSolution (fun _ hx ↦ (Finset.notMem_empty _ hx).elim) false,
      condReflectOp_prodState_false,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    ext ⟨b, x⟩
    simp
  have hstep : ∀ j, algoUnconvergedState P x₀ ∅ j =
      ((-1 : ℂ) ^ j) • prodState (ket false) (P (ket x₀)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [algoUnconvergedState_succ, algoPostFixedPointState_eq_apply,
        algoBeforeCheckState_eq_iterate, ih,
        dataLift_iterate_smul, dataLift_iterate_prodState, hG_iter, map_smul, hF, map_smul,
        map_neg, ancillaProj_prodState_self, smul_neg, ← neg_smul, pow_succ']
      simp
  refine ⟨hstep j, ?_⟩
  rw [algoSuccessBranch_eq_proj, algoPostFixedPointState_eq_apply,
    algoBeforeCheckState_eq_iterate, hstep j,
    dataLift_iterate_smul, dataLift_iterate_prodState, hG_iter, map_smul, hF, map_smul, map_neg,
    ancillaProj_prodState_ne Bool.false_ne_true.symm, neg_zero, smul_zero]

/-- When `S = Finset.univ` (`M = N`), Algorithm 1 converges with probability `1` at check `j = 0`
in a single oracle call (`O₀ = 1`) and collapses onto a solution with certainty. -/
theorem algo_all_solutions (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι) (j : ℕ) :
    algoCumSuccessProb P x₀ Finset.univ j = 1 ∧
      algoExpectedQueries P x₀ Finset.univ j = 1 ∧
      (algoSuccessBranch P x₀ Finset.univ j ≠ 0 →
        measureProb (postMeasure true (algoPostFixedPointState P x₀ Finset.univ j))
          Finset.univ = 1) := by
  have hF0 : algoPostFixedPointState P x₀ Finset.univ 0 = prodState (ket true) (P (ket x₀)) := by
    rw [algoPostFixedPointState_eq_apply, algoBeforeCheckState_eq_iterate, groverCount_zero,
      Function.iterate_zero, id_eq, algoUnconvergedState_zero, fixedPointOp_apply,
      flagOp_prodState_solution (fun x hx ↦ (hx (Finset.mem_univ x)).elim) false,
      Bool.not_false, condReflectOp_prodState_true]
  have hsucc0 : algoSuccessBranch P x₀ Finset.univ 0 = prodState (ket true) (P (ket x₀)) := by
    rw [algoSuccessBranch_eq_proj, hF0, ancillaProj_prodState_self]
  have hunconv1 : algoUnconvergedState P x₀ Finset.univ 1 = 0 := by
    rw [algoUnconvergedState_succ, hF0, ancillaProj_prodState_ne Bool.false_ne_true]
  have hunconv_pos : ∀ k, algoUnconvergedState P x₀ Finset.univ (k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact hunconv1
    | succ k ih => exact (ancillaProj_zero_state P x₀ Finset.univ ih).1
  have hsucc_pos : ∀ k, algoSuccessBranch P x₀ Finset.univ (k + 1) = 0 := fun k ↦
    (ancillaProj_zero_state P x₀ Finset.univ (hunconv_pos k)).2
  have hprob0 : algoFirstSuccessProb P x₀ Finset.univ 0 = 1 := by
    rw [algoFirstSuccessProb_eq_norm_sq, hsucc0, norm_prodState, norm_ket, P.norm_map, norm_ket,
      one_mul, one_pow]
  have hprob_pos : ∀ k, algoFirstSuccessProb P x₀ Finset.univ (k + 1) = 0 := fun k ↦ by
    rw [algoFirstSuccessProb_eq_norm_sq, hsucc_pos k, norm_zero, zero_pow two_ne_zero]
  have hcum : algoCumSuccessProb P x₀ Finset.univ j = 1 := by
    rw [algoCumSuccessProb_eq_sum, Finset.sum_eq_single 0]
    · exact hprob0
    · intro l _ hl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      exact hprob_pos k
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.succ_pos j))).elim
  have hexp : algoExpectedQueries P x₀ Finset.univ j = 1 := by
    rw [algoExpectedQueries_eq_sum, hunconv_pos j, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, Finset.sum_eq_single 0]
    · rw [cumOracleCost_eq, pow_zero, Nat.cast_one, one_mul, hprob0]
    · intro l _ hl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      rw [hprob_pos k, mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.succ_pos j))).elim
  refine ⟨hcum, hexp, fun hne ↦ ?_⟩
  cases j with
  | zero =>
    have hcond : condState true (algoPostFixedPointState P x₀ Finset.univ 0) = P (ket x₀) := by
      rw [hF0, condState_prodState]
      simp
    have hne' : condState true (algoPostFixedPointState P x₀ Finset.univ 0) ≠ 0 := by
      rw [hcond]
      intro h0
      have h1 : ‖P (ket x₀)‖ = 1 := by rw [P.norm_map, norm_ket]
      rw [h0, norm_zero] at h1
      norm_num at h1
    rw [measureProb_univ, norm_postMeasure true _ hne', one_pow]
  | succ k =>
    exact (hne (hsucc_pos k)).elim

end BoundaryCases

section HeadlineTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Main Theorem (General State Preparation)**: for any finite search space `ι` of size `N`,
unitary preparation `P̂|x₀⟩ = cos θ |R⟩ + sin θ |S⟩` with `θ = arcsin(√(M / N))` and
`1 ≤ M < N`, Algorithm 1 (`alg: FPS`):
1. produces zero false positives at every check `j`;
2. has monotonically non-decreasing cumulative success probability (no soufflé problem);
3. reaches success probability at least `25 / 27 > 0.9259` within some check `t ≤ a(N) - 1`
   costing strictly fewer than `π √(N / M)` oracle calls (and maintains `≥ 25 / 27` through
   the full schedule `a(N) - 1`);
4. has expected total oracle calls at most `(3 / 2) √(N / M)` for every cutoff `j`. -/
theorem fixedPointSearch_general {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι}
    (hM : 1 ≤ S.card) (hMN : S.card < Fintype.card ι)
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec (fpSearchAngle (Fintype.card ι) S.card)) :
    (∀ j, algoSuccessBranch P x₀ S j ≠ 0 →
        measureProb (postMeasure true (algoPostFixedPointState P x₀ S j)) S = 1) ∧
      (∀ j₁ j₂, j₁ ≤ j₂ → algoCumSuccessProb P x₀ S j₁ ≤ algoCumSuccessProb P x₀ S j₂) ∧
      (∃ t ≤ scheduleLen (Fintype.card ι) - 1,
        25 / 27 ≤ algoCumSuccessProb P x₀ S t ∧
        (9259 : ℝ) / 10000 ≤ algoCumSuccessProb P x₀ S t ∧
        (cumOracleCost t : ℝ) < Real.pi * Real.sqrt ((Fintype.card ι : ℝ) / S.card)) ∧
      25 / 27 ≤ algoCumSuccessProb P x₀ S (scheduleLen (Fintype.card ι) - 1) ∧
      (∀ j, algoExpectedQueries P x₀ S j ≤
        3 / 2 * Real.sqrt ((Fintype.card ι : ℝ) / S.card)) := by
  refine ⟨fun j hne ↦ algoSuccessBranch_solution_certainty hR_supp hS_supp hR_norm hS_norm hψ hne,
    fun j₁ j₂ hle ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [algoCumSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ,
      algoCumSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ]
    exact cumSuccessProb_mono _ hle
  · obtain ⟨t, ht, hprob, hcost⟩ := exists_check_guaranteed_bound hM hMN.le
    refine ⟨t, ht, ?_, ?_, hcost⟩
    · rwa [algoCumSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ]
    · rw [algoCumSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ]
      linarith
  · rw [algoCumSuccessProb_eq hR_supp hS_supp hR_norm hS_norm hψ]
    exact cumSuccessProb_schedule_ge hM hMN.le
  · rw [algoExpectedQueries_eq hR_supp hS_supp hR_norm hS_norm hψ]
    exact (expectedQueries_le_three_halves_sqrt hM hMN.le j).2

/-- **Main Theorem (Uniform Superposition, All `1 ≤ M ≤ N`)**: for any finite search space `ι`,
any unitary `P` preparing the uniform superposition from `|x₀⟩`, and any nonempty marked set
`S : Finset ι`, Algorithm 1 guarantees zero false positives, monotonic convergence,
`≥ 25 / 27 > 0.9259` success probability in strictly fewer than `π √(N / M)` worst-case oracle
calls, and at most `(3 / 2) √(N / M)` expected oracle calls. -/
theorem fixedPointSearch_uniform {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} (hS : S.Nonempty)
    (hunif : ∀ x : ι, (P (ket x₀)).ofLp x = ((Real.sqrt (Fintype.card ι : ℝ) : ℝ)⁻¹ : ℂ)) :
    (∀ j, algoSuccessBranch P x₀ S j ≠ 0 →
        measureProb (postMeasure true (algoPostFixedPointState P x₀ S j)) S = 1) ∧
      (∀ j₁ j₂, j₁ ≤ j₂ → algoCumSuccessProb P x₀ S j₁ ≤ algoCumSuccessProb P x₀ S j₂) ∧
      (∃ t ≤ scheduleLen (Fintype.card ι) - 1,
        25 / 27 ≤ algoCumSuccessProb P x₀ S t ∧
        (9259 : ℝ) / 10000 ≤ algoCumSuccessProb P x₀ S t ∧
        (cumOracleCost t : ℝ) < Real.pi * Real.sqrt ((Fintype.card ι : ℝ) / S.card)) ∧
      25 / 27 ≤ algoCumSuccessProb P x₀ S (scheduleLen (Fintype.card ι) - 1) ∧
      (∀ j, algoExpectedQueries P x₀ S j ≤
        3 / 2 * Real.sqrt ((Fintype.card ι : ℝ) / S.card)) := by
  have hM : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hMN : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  rcases eq_or_lt_of_le hMN with hEq | hLt
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hEq
    subst hSuniv
    have hcard_pos : (0 : ℝ) < Fintype.card ι := by
      have : 1 ≤ Fintype.card ι := by simpa using hM
      exact_mod_cast (by omega : 0 < Fintype.card ι)
    have hsqrt1 : Real.sqrt ((Fintype.card ι : ℝ) / (Finset.univ : Finset ι).card) = 1 := by
      simp [div_self hcard_pos.ne']
    refine ⟨fun j hne ↦ (algo_all_solutions P x₀ j).2.2 hne,
      fun j₁ j₂ _ ↦ by rw [(algo_all_solutions P x₀ j₁).1, (algo_all_solutions P x₀ j₂).1],
      ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩, ?_, fun j ↦ ?_⟩
    · rw [(algo_all_solutions P x₀ 0).1]
      norm_num
    · rw [(algo_all_solutions P x₀ 0).1]
      norm_num
    · rw [cumOracleCost_eq, pow_zero, Nat.cast_one, hsqrt1, mul_one]
      linarith [Real.pi_gt_three]
    · rw [(algo_all_solutions P x₀ _).1]
      norm_num
    · rw [(algo_all_solutions P x₀ j).2.1, hsqrt1, mul_one]
      norm_num
  · exact fixedPointSearch_general hM hLt (uniformNonSolState_support S)
      (uniformSolState_support S) (norm_uniformNonSolState hLt) (norm_uniformSolState hS)
      (uniform_state_decomposition hM hLt hunif)

/-- **Main Theorem (`n`-Qubit Circuit Instantiation)**: on `n` data qubits
(`Cslib.Quantum.Qubits n`, `N = 2^n`) prepared by `H^{⊗ n}` (`walshHadamard n`) from `|0⟩^{⊗ n}`
with any nonempty solution set `S : Finset (Fin n → Bool)`, Algorithm 1 satisfies all four
correctness, fixed-point, worst-case query, and expected query guarantees unconditionally. -/
theorem fixedPointSearch_qubits (n : ℕ) {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    (∀ j, algoSuccessBranch (walshHadamard n) (zeroBits n) S j ≠ 0 →
        measureProb (postMeasure true
          (algoPostFixedPointState (walshHadamard n) (zeroBits n) S j)) S = 1) ∧
      (∀ j₁ j₂, j₁ ≤ j₂ →
        algoCumSuccessProb (walshHadamard n) (zeroBits n) S j₁ ≤
          algoCumSuccessProb (walshHadamard n) (zeroBits n) S j₂) ∧
      (∃ t ≤ scheduleLen (2 ^ n) - 1,
        25 / 27 ≤ algoCumSuccessProb (walshHadamard n) (zeroBits n) S t ∧
        (9259 : ℝ) / 10000 ≤ algoCumSuccessProb (walshHadamard n) (zeroBits n) S t ∧
        (cumOracleCost t : ℝ) < Real.pi * Real.sqrt ((2 ^ n : ℝ) / S.card)) ∧
      25 / 27 ≤ algoCumSuccessProb (walshHadamard n) (zeroBits n) S (scheduleLen (2 ^ n) - 1) ∧
      (∀ j, algoExpectedQueries (walshHadamard n) (zeroBits n) S j ≤
        3 / 2 * Real.sqrt ((2 ^ n : ℝ) / S.card)) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  have hunif : ∀ y : Fin n → Bool,
      (walshHadamard n (ket (zeroBits n))).ofLp y =
        ((Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ)⁻¹ : ℂ) := by
    intro y
    rw [hcard, walshHadamard_ket_zeroBits]
  have h := fixedPointSearch_uniform (P := walshHadamard n) (x₀ := zeroBits n) hS hunif
  rw [hcard] at h
  simpa using h

/-- **No-Solution Theorem (`M = 0`, `main.tex:202–204`, Algorithm 1 line 570)**: when `S = ∅` on
a nonempty search space `ι` of size `N ≥ 1`, Algorithm 1 never triggers a false success
(`algoCumSuccessProb = 0` at every check) and exhausts the schedule in deterministically
`2^{a(N) - 1}` oracle calls satisfying `(π / 2) √N ≤ O_{a(N) - 1} < π √N`. -/
theorem fixedPointSearch_no_solution [Nonempty ι]
    (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι) :
    (∀ j, algoSuccessBranch P x₀ ∅ j = 0 ∧ algoCumSuccessProb P x₀ ∅ j = 0) ∧
      algoExpectedQueries P x₀ ∅ (scheduleLen (Fintype.card ι) - 1) =
        (cumOracleCost (scheduleLen (Fintype.card ι) - 1) : ℝ) ∧
      Real.pi / 2 * Real.sqrt (Fintype.card ι : ℝ) ≤
        (cumOracleCost (scheduleLen (Fintype.card ι) - 1) : ℝ) ∧
      (cumOracleCost (scheduleLen (Fintype.card ι) - 1) : ℝ) <
        Real.pi * Real.sqrt (Fintype.card ι : ℝ) := by
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hfirst : ∀ l, algoFirstSuccessProb P x₀ ∅ l = 0 := fun l ↦ by
    rw [algoFirstSuccessProb_eq_norm_sq, (algo_empty_solution P x₀ l).2, norm_zero,
      zero_pow two_ne_zero]
  have hcum : ∀ j, algoCumSuccessProb P x₀ ∅ j = 0 := fun j ↦ by
    rw [algoCumSuccessProb_eq_sum]
    exact Finset.sum_eq_zero fun l _ ↦ hfirst l
  have hexp : algoExpectedQueries P x₀ ∅ (scheduleLen (Fintype.card ι) - 1) =
      (cumOracleCost (scheduleLen (Fintype.card ι) - 1) : ℝ) := by
    rw [algoExpectedQueries_eq_sum, (algo_empty_solution P x₀ _).1, norm_smul, norm_prodState,
      norm_ket, P.norm_map, norm_ket, one_mul, mul_one, norm_pow, norm_neg, norm_one, one_pow,
      one_pow, mul_one]
    have hsum0 : ∑ l ∈ Finset.range (scheduleLen (Fintype.card ι) - 1 + 1),
        (cumOracleCost l : ℝ) * algoFirstSuccessProb P x₀ ∅ l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hfirst l, mul_zero]
    rw [hsum0, zero_add]
  have hbounds := noSolution_oracle_bound hN
  exact ⟨fun j ↦ ⟨(algo_empty_solution P x₀ j).2, hcum j⟩, hexp, hbounds.1, hbounds.2⟩

end HeadlineTheorems

section ConcreteWitnesses

/-- Non-degenerate 3-qubit (`N = 8`, `M = 2`) joint-hypothesis witness confirming non-vacuity of
`fixedPointSearch_qubits` and `fixedPointSearch_general` on an intended-domain quantum system. -/
theorem fixedPointSearch_threeQubit_witness :
    let S : Finset (Fin 3 → Bool) := {fun _ ↦ true, fun i ↦ decide (i = 0)}
    S.card = 2 ∧
      25 / 27 ≤ algoCumSuccessProb (walshHadamard 3) (zeroBits 3) S (scheduleLen 8 - 1) ∧
      algoExpectedQueries (walshHadamard 3) (zeroBits 3) S (scheduleLen 8 - 1) ≤ 3 := by
  intro S
  have hne : (fun _ : Fin 3 ↦ true) ≠ (fun i : Fin 3 ↦ decide (i = 0)) := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  have hcard : S.card = 2 := Finset.card_pair hne
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmain := fixedPointSearch_qubits 3 hS
  refine ⟨hcard, ?_, ?_⟩
  · simpa using hmain.2.2.2.1
  · have hexp := hmain.2.2.2.2 (scheduleLen 8 - 1)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval : (3 : ℝ) / 2 * Real.sqrt ((2 ^ 3 : ℝ) / (S.card : ℝ)) = 3 := by
      rw [hcard]
      norm_num [h4]
    rw [hval] at hexp
    exact hexp

/-- Concrete finite-database sharpness witness (`N = 6`, `M = 5`): here `cos θ = 1 / √6`, so
`c = 0`, `checkAngle θ 0 = arccos(1 / √6)`, and the 2-check probability equals `25 / 27`
exactly (`main.tex:603`). -/
theorem twoCheckProb_sixState_sharp_witness :
    fpSearchAngle 6 5 = Real.arccos (1 / Real.sqrt 6) ∧
      cumSuccessProb (fpSearchAngle 6 5) 1 = 25 / 27 := by
  have hcos : Real.cos (fpSearchAngle 6 5) = 1 / Real.sqrt 6 := by
    rw [cos_searchAngle]
    have hsub : (1 : ℝ) - (5 : ℕ) / (6 : ℕ) = 1 / 6 := by norm_num
    rw [hsub, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hθ0 : 0 ≤ fpSearchAngle 6 5 := searchAngle_nonneg 6 5
  have hθpi : fpSearchAngle 6 5 ≤ Real.pi := by
    have hle : fpSearchAngle 6 5 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    linarith [Real.pi_pos]
  have hθ : fpSearchAngle 6 5 = Real.arccos (1 / Real.sqrt 6) := by
    rw [← hcos, Real.arccos_cos hθ0 hθpi]
  refine ⟨hθ, ?_⟩
  rw [cumSuccessProb_eq_one_sub_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, checkAngle_zero, checkAngle_succ, checkAngle_zero, hθ]
  have hmin := twoCheckProb_min_attained
  dsimp only at hmin
  rw [hmin.2.2.1]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2608_29839
