module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Anna Pappa, "Verified
   delegated quantum computation requires techniques beyond cut-and-choose", arXiv:2603.09368,
   https://arxiv.org/abs/2603.09368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09368.StandAloneAndComposable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# General Cut-and-Choose VDQC Tests: Protocol 2, Lemma 1, Theorem 3, and Theorem 4

This module formalizes Appendix A ("General tests") of `arXiv:2603.09368` ("Verified delegated
quantum computation requires techniques beyond cut-and-choose" by Fabian Wiesner and Anna Pappa),
lifting the separability, pure-state, no-ancilla, and uniform-output-round restrictions of
Protocol 1 via quantum `n`-combs (channel networks).

## Main definitions

* `GeneralVDQCProtocol`: **Protocol 2**, parameterized by `k ≥ 1`, round
  distribution `Ω`, arbitrary output-round distributions `ω_n`, register counts `W_{n,k,ℓ}`,
  client ancilla dimension `d_{n,k,ℓ}`, `n`-combs `B_{n,k,ℓ}`, test unitaries `(T_i)_{i=1}^n`,
  general (possibly mixed/entangled) test states `χ_{n,k,ℓ} ∈ D(X^{\otimes W_{n,k,ℓ}} ⊗ Y)`, and
  joint accept/reject POVMs `{μ_{n,k,ℓ}(0), 1 - μ_{n,k,ℓ}(0)}`.
* `GeneralVDQCProtocol.IsStandAloneCorrect`, `IsStandAloneSecureAgainst`, `IsStandAloneSecure`:
  Definition 1 instantiated on Protocol 2.
* `GeneralVDQCProtocol.IsComposableCorrect`, `IsComposableSecureAgainst`, `IsComposableSecure`:
  trace-distance correctness and security instantiated on Protocol 2.

## Main results

* `GeneralVDQCProtocol.phaseAttack_overallAcceptProb_diff_le`: **Lemma 1**, proving `|p_H - p_D|
  ≤ N * |sin (α / 2)|` for every `N ≥ 0` and
  every `α ∈ ℝ`, via the comb diamond-distance contraction bound proved unconditionally in
  `ChannelsAndCombs`.
* `GeneralVDQCProtocol.standAlone_tradeoff_of_angle`, `standAlone_tradeoff_sharp`, and
  `standAlone_tradeoff`: **Theorem 3**, proving
  `ε_H + ε_D ≥ 4 / (27 N²) ≥ 1 / (7 N²)` for all `N ≥ 2 / 3` (and the exact angle-dependent bound
  for all `N ≥ 0`).
* `GeneralVDQCProtocol.composable_tradeoff_of_angle` and `composable_tradeoff`: **Theorem 4**
  (Appendix A.3, composable security), proving `ε_H + ε_D ≥ 1 / (4 N)` for all `N ≥ 1 / 2` (and
  the exact angle-dependent bound for all `N ≥ 0`).
-/

public section

namespace Papers.arxiv_2603_09368

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Protocol 2: General `n`-comb cut-and-choose VDQC -/

section Protocol2

/-- **Protocol 2** (`arXiv:2603.09368`, Appendix A.1): a general
cut-and-choose VDQC protocol with arbitrary output-round distributions `ω_n`, adaptive/entangled
test strategies encoded by `n`-combs `B_{n,k,ℓ}`, general mixed test states `χ_{n,k,ℓ}` on
`X^{\otimes W_{n,k,ℓ}} ⊗ Y`, and joint accept/reject POVM measurements on test and ancilla
registers. -/
structure GeneralVDQCProtocol where
  /-- Number of qubits `k ≥ 1` of the delegated computation (`k ∈ ℕ₊`). -/
  k : ℕ
  /-- At least one qubit. -/
  hk : 0 < k
  /-- Probability distribution `Ω : ℕ → [0, 1]` over the number of test rounds `n`. -/
  roundDist : ℕ → ℝ
  /-- Nonnegativity of `Ω(n)`. -/
  roundDist_nonneg : ∀ n, 0 ≤ roundDist n
  /-- Summability of `Ω`. -/
  roundDist_summable : Summable roundDist
  /-- Normalization `∑' n, Ω(n) = 1`. -/
  roundDist_tsum : ∑' n, roundDist n = 1
  /-- Finite expected number of test rounds `N = ∑' n, n * Ω(n)`. -/
  expectedRounds_summable : Summable (fun n : ℕ => (n : ℝ) * roundDist n)
  /-- Output-round distribution `ω_n : Fin (n + 1) → [0, 1]` conditioned on `n`. -/
  outputRoundDist : (n : ℕ) → Fin (n + 1) → ℝ
  /-- Nonnegativity of `ω_n(ℓ)`. -/
  outputRoundDist_nonneg : ∀ n ℓ, 0 ≤ outputRoundDist n ℓ
  /-- Normalization `∑ ℓ, ω_n(ℓ) = 1`. -/
  outputRoundDist_sum : ∀ n, ∑ ℓ : Fin (n + 1), outputRoundDist n ℓ = 1
  /-- Number `W_{n,k,ℓ}` of `k`-qubit registers acted on by the `n`-comb. -/
  numTestRegs : (n : ℕ) → Fin (n + 1) → ℕ
  /-- Dimension of the client's local ancilla space `Y ≅ ℂ^{ancillaDim n ℓ}`. -/
  ancillaDim : (n : ℕ) → Fin (n + 1) → ℕ
  /-- The `n`-comb `B_{n,k,ℓ}` mapping `n` test channels on `X` to a channel on
  `X^{\otimes W_{n,k,ℓ}}`. -/
  comb : (n : ℕ) → (ℓ : Fin (n + 1)) →
    QuantumComb (QubitBasis k) n (RegBasis k (numTestRegs n ℓ)) (RegBasis k (numTestRegs n ℓ))
  /-- Sequence of `n` test unitaries `(T_i)_{i=1}^n ∈ U(X)^n`. -/
  testUnitary : (n : ℕ) → Fin (n + 1) → Fin n → Matrix.unitaryGroup (QubitBasis k) ℂ
  /-- Initial test state `χ_{n,k,ℓ} ∈ D(X^{\otimes W_{n,k,ℓ}} ⊗ Y)`. -/
  testState : (n : ℕ) → (ℓ : Fin (n + 1)) →
    Matrix (RegBasis k (numTestRegs n ℓ) × Fin (ancillaDim n ℓ))
      (RegBasis k (numTestRegs n ℓ) × Fin (ancillaDim n ℓ)) ℂ
  /-- `testState n ℓ` is a density matrix. -/
  testState_isDensityMatrix : ∀ n ℓ, IsDensityMatrix (testState n ℓ)
  /-- Binary accept/reject POVM `{μ_{n,k,ℓ}(0), 1 - μ_{n,k,ℓ}(0)}` (`false` = accept). -/
  meas : (n : ℕ) → (ℓ : Fin (n + 1)) →
    POVM Bool (RegBasis k (numTestRegs n ℓ) × Fin (ancillaDim n ℓ))

namespace GeneralVDQCProtocol

/-- Expected number of test rounds `N = ∑' n, n * Ω(n)`. -/
@[expose] noncomputable def expectedRounds (π : GeneralVDQCProtocol) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * π.roundDist n

/-- Expected number of test rounds is nonnegative. -/
theorem expectedRounds_nonneg (π : GeneralVDQCProtocol) : 0 ≤ π.expectedRounds :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (π.roundDist_nonneg n)

/-- Output density matrix on `X^{\otimes W_{n,k,ℓ}} ⊗ Y` after running the `n`-comb with server
strategy `A` plugged into the `n` holes. -/
@[expose] def testOutput (π : GeneralVDQCProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) :
    Matrix (RegBasis π.k (π.numTestRegs n ℓ) × Fin (π.ancillaDim n ℓ))
      (RegBasis π.k (π.numTestRegs n ℓ) × Fin (π.ancillaDim n ℓ)) ℂ :=
  (((π.comb n ℓ).eval fun i => A (π.testUnitary n ℓ i)).tensorId
    (Fin (π.ancillaDim n ℓ))).apply (π.testState n ℓ)

/-- `testOutput` is a density matrix. -/
theorem isDensityMatrix_testOutput (π : GeneralVDQCProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : IsDensityMatrix (π.testOutput A n ℓ) :=
  QuantumChannel.apply_isDensityMatrix _ (π.testState_isDensityMatrix n ℓ)

/-- Acceptance probability `p_{(n,k,ℓ)}^A` for fixed `(n, ℓ)` under server strategy `A`
(`arXiv:2603.09368`, lines 490–491). -/
@[expose] noncomputable def acceptProb (π : GeneralVDQCProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : ℝ :=
  (π.meas n ℓ).densityProb (π.testOutput A n ℓ) false

/-- Round acceptance probabilities lie in `[0, 1]`. -/
theorem acceptProb_mem_Icc (π : GeneralVDQCProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : π.acceptProb A n ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  have hdm := π.isDensityMatrix_testOutput A n ℓ
  refine ⟨(π.meas n ℓ).densityProb_nonneg hdm.posSemidef false, ?_⟩
  have hsum := (π.meas n ℓ).sum_densityProb (π.testOutput A n ℓ)
  rw [Fintype.sum_bool, hdm.trace_eq_one, Complex.one_re] at hsum
  have htrue := (π.meas n ℓ).densityProb_nonneg hdm.posSemidef true
  unfold acceptProb
  linarith

/-- Overall acceptance probability `p_A = ∑' n, Ω(n) ∑ ℓ, ω_n(ℓ) p_{(n,k,ℓ)}^A`
(`arXiv:2603.09368`, lines 495–496). -/
@[expose] noncomputable def overallAcceptProb (π : GeneralVDQCProtocol)
    (A : ServerAttack π.k) : ℝ :=
  ∑' n : ℕ, π.roundDist n * ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ

/-- Summability of the series defining `overallAcceptProb`. -/
theorem overallAcceptProb_summable (π : GeneralVDQCProtocol) (A : ServerAttack π.k) :
    Summable fun n : ℕ =>
      π.roundDist n * ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) π.roundDist_summable
  · exact mul_nonneg (π.roundDist_nonneg n)
      (Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (π.outputRoundDist_nonneg n ℓ) (π.acceptProb_mem_Icc A n ℓ).1)
  · have hsum_le : ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ ≤ 1 := by
      calc
        ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ
            ≤ ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * 1 :=
              Finset.sum_le_sum fun ℓ _ =>
                mul_le_mul_of_nonneg_left (π.acceptProb_mem_Icc A n ℓ).2
                  (π.outputRoundDist_nonneg n ℓ)
        _ = 1 := by simp [π.outputRoundDist_sum n]
    nlinarith [π.roundDist_nonneg n]

/-- Overall acceptance probability lies in `[0, 1]`. -/
theorem overallAcceptProb_mem_Icc (π : GeneralVDQCProtocol) (A : ServerAttack π.k) :
    π.overallAcceptProb A ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (π.roundDist_nonneg n)
      (Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (π.outputRoundDist_nonneg n ℓ) (π.acceptProb_mem_Icc A n ℓ).1), ?_⟩
  have hle (n : ℕ) :
      π.roundDist n * ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ ≤
        π.roundDist n := by
    have hsum_le : ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ ≤ 1 := by
      calc
        ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ
            ≤ ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * 1 :=
              Finset.sum_le_sum fun ℓ _ =>
                mul_le_mul_of_nonneg_left (π.acceptProb_mem_Icc A n ℓ).2
                  (π.outputRoundDist_nonneg n ℓ)
        _ = 1 := by simp [π.outputRoundDist_sum n]
    nlinarith [π.roundDist_nonneg n]
  calc
    π.overallAcceptProb A ≤ ∑' n : ℕ, π.roundDist n :=
      (π.overallAcceptProb_summable A).tsum_le_tsum hle π.roundDist_summable
    _ = 1 := π.roundDist_tsum

/-- Overall acceptance probability is `0` when every round accepts with probability `0`. -/
theorem overallAcceptProb_eq_zero_of_acceptProb_eq_zero (π : GeneralVDQCProtocol)
    (A : ServerAttack π.k) (h : ∀ n ℓ, π.acceptProb A n ℓ = 0) :
    π.overallAcceptProb A = 0 := by
  unfold overallAcceptProb
  simp [h]

/-- Overall acceptance probability is `1` when every round accepts with probability `1`. -/
theorem overallAcceptProb_eq_one_of_acceptProb_eq_one (π : GeneralVDQCProtocol)
    (A : ServerAttack π.k) (h : ∀ n ℓ, π.acceptProb A n ℓ = 1) :
    π.overallAcceptProb A = 1 := by
  unfold overallAcceptProb
  have hterm (n : ℕ) :
      π.roundDist n * ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * π.acceptProb A n ℓ =
        π.roundDist n := by
    simp [h, π.outputRoundDist_sum n]
  simp_rw [hterm]
  exact π.roundDist_tsum

/-- Average output state `ρ_A = p_A · embedAccept ((A U) ψ) + (1 - p_A) · |⊥⟩⟨⊥|` of Protocol 2
on input `(ψ, U)` under server strategy `A`. -/
@[expose] noncomputable def outputState (π : GeneralVDQCProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k) :
    Matrix (OutputBasis π.k) (OutputBasis π.k) ℂ :=
  idealMixture (π.overallAcceptProb A) ((A U).apply ψ)

/-- Honest output state `ρ_H` of Protocol 2 on input `(ψ, U)`. -/
@[expose] noncomputable def honestOutputState (π : GeneralVDQCProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) :
    Matrix (OutputBasis π.k) (OutputBasis π.k) ℂ :=
  π.outputState ψ U (ServerAttack.honest π.k)

/-- Honest output fidelity equals the honest acceptance probability `p_H`. -/
theorem fidelity_honestOutputState (π : GeneralVDQCProtocol)
    {ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ} (hψ : IsDensityMatrix ψ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) :
    fidelity (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ)) =
      π.overallAcceptProb (ServerAttack.honest π.k) := by
  have hp := π.overallAcceptProb_mem_Icc (ServerAttack.honest π.k)
  have hUψ : IsDensityMatrix (densityConj U.1 ψ) := by
    have h := (ServerAttack.honest π.k U).apply_isDensityMatrix hψ
    rwa [ServerAttack.honest_apply] at h
  simp only [honestOutputState, outputState, ServerAttack.honest_apply]
  exact fidelity_honest_accept hp.1 hp.2 hUψ

/-- Honest output trace distance equals `1 - p_H`. -/
theorem traceDistance_honestOutputState (π : GeneralVDQCProtocol)
    {ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ} (hψ : IsDensityMatrix ψ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) :
    traceDistance (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ)) =
      1 - π.overallAcceptProb (ServerAttack.honest π.k) := by
  have hp := π.overallAcceptProb_mem_Icc (ServerAttack.honest π.k)
  have hUψ : IsDensityMatrix (densityConj U.1 ψ) := by
    have h := (ServerAttack.honest π.k U).apply_isDensityMatrix hψ
    rwa [ServerAttack.honest_apply] at h
  simp only [honestOutputState, outputState, ServerAttack.honest_apply]
  exact traceDistance_honest_accept hp.2 hUψ

/-- Whenever the acceptance probability vanishes, `outputState` reduces to `idealMixture 0 _`. -/
theorem outputState_eq_idealMixture_zero (π : GeneralVDQCProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k)
    (h : π.overallAcceptProb A = 0) :
    π.outputState ψ U A = idealMixture 0 ((A U).apply ψ) := by
  simp only [outputState, h]

/-- The protocol output state is a density matrix whenever `ψ` is. -/
theorem isDensityMatrix_outputState (π : GeneralVDQCProtocol)
    {ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ} (hψ : IsDensityMatrix ψ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k) :
    IsDensityMatrix (π.outputState ψ U A) :=
  isDensityMatrix_idealMixture (π.overallAcceptProb_mem_Icc A).1
    (π.overallAcceptProb_mem_Icc A).2 ((A U).apply_isDensityMatrix hψ)

/-! ### Lemma 1: Acceptance-probability gap for general `n`-comb tests -/

/-- Round-wise acceptance-probability gap for Protocol 2:
`|p_{(n,k,ℓ)}^H - p_{(n,k,ℓ)}^D| ≤ n * |sin (α / 2)|`. -/
theorem phaseAttack_acceptProb_diff_le (π : GeneralVDQCProtocol) (after : Bool) (α : ℝ)
    (n : ℕ) (ℓ : Fin (n + 1)) :
    |π.acceptProb (ServerAttack.honest π.k) n ℓ -
        π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ| ≤
      (n : ℝ) * |Real.sin (α / 2)| := by
  have hhel := (π.meas n ℓ).abs_sum_densityProb_sub_le_traceDistance {false}
    (π.isDensityMatrix_testOutput (ServerAttack.honest π.k) n ℓ)
    (π.isDensityMatrix_testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)
  simp only [Finset.sum_singleton] at hhel
  change |π.acceptProb (ServerAttack.honest π.k) n ℓ -
      π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ| ≤
    traceDistance (π.testOutput (ServerAttack.honest π.k) n ℓ)
      (π.testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ) at hhel
  have hcomb := QuantumComb.traceDistance_eval_tensorId_le (π.comb n ℓ)
    (fun i => ServerAttack.honest π.k (π.testUnitary n ℓ i))
    (fun i => ServerAttack.phaseAttack π.k π.hk after α (π.testUnitary n ℓ i))
    (π.testState_isDensityMatrix n ℓ)
  have hhole (i : Fin n) :
      diamondDistance (ServerAttack.honest π.k (π.testUnitary n ℓ i))
        (ServerAttack.phaseAttack π.k π.hk after α (π.testUnitary n ℓ i)) ≤
        |Real.sin (α / 2)| :=
    ServerAttack.diamondDistance_honest_phaseAttack_le π.k π.hk after α (π.testUnitary n ℓ i)
  calc
    |π.acceptProb (ServerAttack.honest π.k) n ℓ -
        π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ|
        ≤ traceDistance (π.testOutput (ServerAttack.honest π.k) n ℓ)
            (π.testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ) := hhel
    _ ≤ ∑ i : Fin n, diamondDistance (ServerAttack.honest π.k (π.testUnitary n ℓ i))
            (ServerAttack.phaseAttack π.k π.hk after α (π.testUnitary n ℓ i)) := hcomb
    _ ≤ ∑ _i : Fin n, |Real.sin (α / 2)| := Finset.sum_le_sum fun i _ => hhole i
    _ = (n : ℝ) * |Real.sin (α / 2)| := by simp

/-- **Lemma 1** (`arXiv:2603.09368`, lines 487–503):
for any Protocol 2 and any phase angle `α ∈ ℝ` (applied either before or after the delegated
unitary), `|p_H - p_D| ≤ N * |sin (α / 2)|`, where `N` is the expected number of test rounds.
Holds unconditionally for all `N ≥ 0`. -/
theorem phaseAttack_overallAcceptProb_diff_le (π : GeneralVDQCProtocol) (after : Bool) (α : ℝ) :
    |π.overallAcceptProb (ServerAttack.honest π.k) -
        π.overallAcceptProb (ServerAttack.phaseAttack π.k π.hk after α)| ≤
      π.expectedRounds * |Real.sin (α / 2)| := by
  have hsum_diff :
      π.overallAcceptProb (ServerAttack.honest π.k) -
          π.overallAcceptProb (ServerAttack.phaseAttack π.k π.hk after α) =
        ∑' n : ℕ, π.roundDist n *
          ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
            (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ) := by
    unfold overallAcceptProb
    rw [← Summable.tsum_sub (π.overallAcceptProb_summable _) (π.overallAcceptProb_summable _)]
    refine tsum_congr fun n => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hterm_le (n : ℕ) :
      |π.roundDist n *
          ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
            (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| ≤
        ((n : ℝ) * π.roundDist n) * |Real.sin (α / 2)| := by
    rw [abs_mul, abs_of_nonneg (π.roundDist_nonneg n)]
    have hinner :
        |∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
            (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| ≤
          (n : ℝ) * |Real.sin (α / 2)| := by
      calc
        |∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
              (π.acceptProb (ServerAttack.honest π.k) n ℓ -
                π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
            ≤ ∑ ℓ : Fin (n + 1), |π.outputRoundDist n ℓ *
                (π.acceptProb (ServerAttack.honest π.k) n ℓ -
                  π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ * ((n : ℝ) * |Real.sin (α / 2)|) := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              rw [abs_mul, abs_of_nonneg (π.outputRoundDist_nonneg n ℓ)]
              exact mul_le_mul_of_nonneg_left (π.phaseAttack_acceptProb_diff_le after α n ℓ)
                (π.outputRoundDist_nonneg n ℓ)
        _ = (∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ) * ((n : ℝ) * |Real.sin (α / 2)|) :=
              (Finset.sum_mul _ _ _).symm
        _ = (n : ℝ) * |Real.sin (α / 2)| := by rw [π.outputRoundDist_sum n, one_mul]
    calc
      π.roundDist n *
          |∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
            (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
          ≤ π.roundDist n * ((n : ℝ) * |Real.sin (α / 2)|) :=
            mul_le_mul_of_nonneg_left hinner (π.roundDist_nonneg n)
      _ = ((n : ℝ) * π.roundDist n) * |Real.sin (α / 2)| := by ring
  have hsum_rhs : Summable fun n : ℕ => ((n : ℝ) * π.roundDist n) * |Real.sin (α / 2)| :=
    π.expectedRounds_summable.mul_right |Real.sin (α / 2)|
  have hsum_abs : Summable fun n : ℕ =>
      |π.roundDist n *
        ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
          (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_rhs
  have hsum_norm : Summable fun n : ℕ =>
      ‖π.roundDist n *
        ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
          (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)‖ := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  rw [hsum_diff]
  calc
    |∑' n : ℕ, π.roundDist n *
          ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
            (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
        ≤ ∑' n : ℕ, |π.roundDist n *
            ∑ ℓ : Fin (n + 1), π.outputRoundDist n ℓ *
              (π.acceptProb (ServerAttack.honest π.k) n ℓ -
                π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ((n : ℝ) * π.roundDist n) * |Real.sin (α / 2)| :=
          hsum_abs.tsum_le_tsum hterm_le hsum_rhs
    _ = π.expectedRounds * |Real.sin (α / 2)| := by rw [tsum_mul_right]; rfl

/-! ### Theorem 3: Fidelity-based stand-alone security for Protocol 2 -/

/-- Definition 1 (Correctness) instantiated for Protocol 2. -/
@[expose] def IsStandAloneCorrect (π : GeneralVDQCProtocol) (εH : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ),
      1 - εH ≤ fidelity (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ))

/-- Definition 1 (Security against attack class `S`) instantiated for Protocol 2. -/
@[expose] def IsStandAloneSecureAgainst (π : GeneralVDQCProtocol)
    (S : Set (ServerAttack π.k)) (εD : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ), ∀ A ∈ S,
      1 - εD ≤ sSup ((fun p : ℝ =>
        fidelity (π.outputState ψ U A) (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1)

/-- Definition 1 (Security against all CPTP server attacks) for Protocol 2. -/
@[expose] def IsStandAloneSecure (π : GeneralVDQCProtocol) (εD : ℝ) : Prop :=
  π.IsStandAloneSecureAgainst Set.univ εD

/-- **Theorem 3 (angle-dependent trade-off, unrestricted `N ≥ 0`)**:
for every `α ∈ ℝ`, `sin (α / 2) ^ 2 * (1 - N * |sin (α / 2)|) ≤ ε_H + ε_D`
(`arXiv:2603.09368`, line 570). -/
theorem standAlone_tradeoff_of_angle (π : GeneralVDQCProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (α : ℝ) :
    Real.sin (α / 2) ^ 2 * (1 - π.expectedRounds * |Real.sin (α / 2)|) ≤ εH + εD := by
  let ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ := pureState (plusTensor π.k)
  have hψ : IsDensityMatrix ψ := isDensityMatrix_pureState (norm_plusTensor π.k)
  let pH := π.overallAcceptProb (ServerAttack.honest π.k)
  have hpH := π.overallAcceptProb_mem_Icc (ServerAttack.honest π.k)
  have hεH : 1 - pH ≤ εH := by
    have hcor := hH ψ hψ 1
    have hhon : π.honestOutputState ψ 1 = idealMixture pH ψ := by
      simp [honestOutputState, outputState, pH, ψ, ServerAttack.honest_one_plusTensor]
    have hconj : densityConj (1 : Matrix.unitaryGroup (QubitBasis π.k) ℂ).1 ψ = ψ := by
      simp [densityConj_one]
    rw [hhon, hconj, fidelity_honest_accept hpH.1 hpH.2 hψ] at hcor
    linarith
  obtain ⟨after, hmem⟩ := hS.exists_phaseAttack_mem α
  let A := ServerAttack.phaseAttack π.k π.hk after α
  let pD := π.overallAcceptProb A
  have hpD := π.overallAcceptProb_mem_Icc A
  have hεD : pD * Real.sin (α / 2) ^ 2 ≤ εD := by
    have hsec := hD ψ hψ 1 A hmem
    have hdis : π.outputState ψ 1 A = idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)) := by
      simp [outputState, pD, ψ, A, ServerAttack.phaseAttack_one_plusTensor]
    have hconj : densityConj (1 : Matrix.unitaryGroup (QubitBasis π.k) ℂ).1 ψ = ψ := by
      simp [densityConj_one]
    rw [hdis, hconj] at hsec
    have hne : ((fun p : ℝ => fidelity (idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)))
        (idealMixture p ψ)) '' Set.Icc 0 1).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hsup_le : sSup ((fun p : ℝ =>
        fidelity (idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)))
          (idealMixture p ψ)) '' Set.Icc 0 1) ≤ 1 - pD * Real.sin (α / 2) ^ 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
      dsimp only
      rw [fidelity_idealMixture hpD.1 hpD.2 hp0 hp1 (posSemidef_pureState _) hψ.posSemidef,
        fidelity_plusPhaseTensor_plusTensor π.k π.hk α]
      have hrew :
          Real.sqrt (pD * p * Real.cos (α / 2) ^ 2) + Real.sqrt ((1 - pD) * (1 - p)) =
            Real.sqrt p * Real.sqrt (pD * Real.cos (α / 2) ^ 2) +
              Real.sqrt (1 - p) * Real.sqrt (1 - pD) := by
        have h1 : pD * p * Real.cos (α / 2) ^ 2 = p * (pD * Real.cos (α / 2) ^ 2) := by ring
        have h2 : (1 - pD) * (1 - p) = (1 - p) * (1 - pD) := by ring
        rw [h1, h2, Real.sqrt_mul hp0, Real.sqrt_mul (sub_nonneg.mpr hp1)]
      rw [hrew]
      have hcs := cauchy_schwarz_sqrt_mix hp0 hp1
        (a := Real.sqrt (pD * Real.cos (α / 2) ^ 2)) (b := Real.sqrt (1 - pD))
      rw [Real.sq_sqrt (mul_nonneg hpD.1 (sq_nonneg _)), Real.sq_sqrt (sub_nonneg.mpr hpD.2)] at hcs
      change (Real.sqrt p * Real.sqrt (pD * Real.cos (α / 2) ^ 2) +
          Real.sqrt (1 - p) * Real.sqrt (1 - pD)) ^ 2 ≤
        pD * Real.cos (α / 2) ^ 2 + (1 - pD) at hcs
      have htrig := Real.sin_sq_add_cos_sq (α / 2)
      have heq : pD * Real.cos (α / 2) ^ 2 + (1 - pD) = 1 - pD * Real.sin (α / 2) ^ 2 := by
        linear_combination pD * htrig
      linarith
    linarith
  have hgap := π.phaseAttack_overallAcceptProb_diff_le after α
  have hsin_le : Real.sin (α / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (α / 2)
  have hsin_nn : 0 ≤ Real.sin (α / 2) ^ 2 := sq_nonneg _
  have h1 : Real.sin (α / 2) ^ 2 * (1 - |pH - pD|) ≤ εH + εD := by
    have hmid : pH - pD ≤ |pH - pD| := le_abs_self _
    nlinarith [hpH.2]
  have h2 : Real.sin (α / 2) ^ 2 * (1 - π.expectedRounds * |Real.sin (α / 2)|) ≤
      Real.sin (α / 2) ^ 2 * (1 - |pH - pD|) := by
    nlinarith [hgap]
  exact h2.trans h1

/-- **Theorem 3 (sharp constant `4 / (27 N²)`)** (`arXiv:2603.09368`, line 574):
when `2 / 3 ≤ N`, `4 / (27 * N ^ 2) ≤ ε_H + ε_D`. -/
theorem standAlone_tradeoff_sharp (π : GeneralVDQCProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (hN : 2 / 3 ≤ π.expectedRounds) :
    4 / (27 * π.expectedRounds ^ 2) ≤ εH + εD := by
  let N := π.expectedRounds
  have hN_pos : 0 < N := by linarith
  let t : ℝ := 2 / (3 * N)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (by positivity)]
    linarith
  let α : ℝ := 2 * Real.arcsin t
  have hsin : Real.sin (α / 2) = t := by
    have harg : α / 2 = Real.arcsin t := by dsimp only [α]; ring
    rw [harg, Real.sin_arcsin (by linarith) ht1]
  have hangle := π.standAlone_tradeoff_of_angle hS hH hD α
  rw [hsin, abs_of_nonneg ht0] at hangle
  change t ^ 2 * (1 - N * t) ≤ εH + εD at hangle
  have heval : t ^ 2 * (1 - N * t) = 4 / (27 * N ^ 2) := by
    dsimp only [t]
    field_simp [hN_pos.ne']
    ring
  linarith

/-- **Theorem 3** (`arXiv:2603.09368`, lines 550–556; repaired with
`2 / 3 ≤ N`): any `ε_H`-correct, `ε_D`-secure Protocol 2 with expected number of test rounds
`N ≥ 2 / 3` satisfies `1 / (7 * N ^ 2) ≤ ε_H + ε_D`. -/
theorem standAlone_tradeoff (π : GeneralVDQCProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (hN : 2 / 3 ≤ π.expectedRounds) :
    1 / (7 * π.expectedRounds ^ 2) ≤ εH + εD := by
  have hsharp := π.standAlone_tradeoff_sharp hS hH hD hN
  have hN_pos : 0 < π.expectedRounds := by linarith
  have hcmp : 1 / (7 * π.expectedRounds ^ 2) ≤ 4 / (27 * π.expectedRounds ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 0 < π.expectedRounds ^ 2 := by positivity
    linarith
  exact hcmp.trans hsharp

/-- **Theorem 3** specialized to security against all CPTP server attacks. -/
theorem standAlone_tradeoff_of_allAttacks (π : GeneralVDQCProtocol)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecure εD)
    (hN : 2 / 3 ≤ π.expectedRounds) :
    1 / (7 * π.expectedRounds ^ 2) ≤ εH + εD :=
  π.standAlone_tradeoff (hasPhaseAttackAccess_univ π.k π.hk) hH hD hN

/-! ### Theorem 4: Composable trace-distance security for Protocol 2 -/

/-- Trace-distance correctness instantiated for Protocol 2. -/
@[expose] def IsComposableCorrect (π : GeneralVDQCProtocol) (εH : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ),
      traceDistance (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ)) ≤ εH

/-- Trace-distance security against attack class `S` instantiated for Protocol 2. -/
@[expose] def IsComposableSecureAgainst (π : GeneralVDQCProtocol)
    (S : Set (ServerAttack π.k)) (εD : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ), ∀ A ∈ S,
      sInf ((fun p : ℝ =>
        traceDistance (π.outputState ψ U A) (idealMixture p (densityConj U.1 ψ))) ''
          Set.Icc 0 1) ≤ εD

/-- Trace-distance security against all CPTP server attacks for Protocol 2. -/
@[expose] def IsComposableSecure (π : GeneralVDQCProtocol) (εD : ℝ) : Prop :=
  π.IsComposableSecureAgainst Set.univ εD

/-- **Theorem 4 (angle-dependent trade-off, unrestricted `N ≥ 0`)**:
for every `α ∈ ℝ`, `|sin (α / 2)| * (1 - N * |sin (α / 2)|) ≤ ε_H + ε_D`
(`arXiv:2603.09368`, line 610). -/
theorem composable_tradeoff_of_angle (π : GeneralVDQCProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecureAgainst S εD)
    (α : ℝ) :
    |Real.sin (α / 2)| * (1 - π.expectedRounds * |Real.sin (α / 2)|) ≤ εH + εD := by
  let ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ := pureState (plusTensor π.k)
  have hψ : IsDensityMatrix ψ := isDensityMatrix_pureState (norm_plusTensor π.k)
  let pH := π.overallAcceptProb (ServerAttack.honest π.k)
  have hpH := π.overallAcceptProb_mem_Icc (ServerAttack.honest π.k)
  have hεH : 1 - pH ≤ εH := by
    have hcor := hH ψ hψ 1
    have hhon : π.honestOutputState ψ 1 = idealMixture pH ψ := by
      simp [honestOutputState, outputState, pH, ψ, ServerAttack.honest_one_plusTensor]
    have hconj : densityConj (1 : Matrix.unitaryGroup (QubitBasis π.k) ℂ).1 ψ = ψ := by
      simp [densityConj_one]
    rw [hhon, hconj, traceDistance_honest_accept hpH.2 hψ] at hcor
    exact hcor
  obtain ⟨after, hmem⟩ := hS.exists_phaseAttack_mem α
  let A := ServerAttack.phaseAttack π.k π.hk after α
  let pD := π.overallAcceptProb A
  have hpD := π.overallAcceptProb_mem_Icc A
  have hεD : pD * |Real.sin (α / 2)| ≤ εD := by
    have hsec := hD ψ hψ 1 A hmem
    have hdis : π.outputState ψ 1 A = idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)) := by
      simp [outputState, pD, ψ, A, ServerAttack.phaseAttack_one_plusTensor]
    have hconj : densityConj (1 : Matrix.unitaryGroup (QubitBasis π.k) ℂ).1 ψ = ψ := by
      simp [densityConj_one]
    rw [hdis, hconj] at hsec
    have hne : ((fun p : ℝ =>
        traceDistance (idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)))
          (idealMixture p ψ)) '' Set.Icc 0 1).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hle_inf : pD * |Real.sin (α / 2)| ≤ sInf ((fun p : ℝ =>
        traceDistance (idealMixture pD (pureState (plusPhaseTensor π.k π.hk α)))
          (idealMixture p ψ)) '' Set.Icc 0 1) := by
      refine le_csInf hne ?_
      rintro _ ⟨p, _, rfl⟩
      have hge := traceDistance_idealMixture_ge hpD.1 p
        (pureState (plusPhaseTensor π.k π.hk α)) hψ
      rwa [traceDistance_plusPhaseTensor_plusTensor π.k π.hk α] at hge
    exact hle_inf.trans hsec
  have hgap := π.phaseAttack_overallAcceptProb_diff_le after α
  have hsin_le : |Real.sin (α / 2)| ≤ 1 := Real.abs_sin_le_one (α / 2)
  have hsin_nn : 0 ≤ |Real.sin (α / 2)| := abs_nonneg _
  have h1 : |Real.sin (α / 2)| * (1 - |pH - pD|) ≤ εH + εD := by
    have hmid : pH - pD ≤ |pH - pD| := le_abs_self _
    nlinarith [hpH.2]
  have h2 : |Real.sin (α / 2)| * (1 - π.expectedRounds * |Real.sin (α / 2)|) ≤
      |Real.sin (α / 2)| * (1 - |pH - pD|) := by
    nlinarith [hgap]
  exact h2.trans h1

/-- **Theorem 4** (`arXiv:2603.09368`, Appendix A.3, lines 580–591; repaired with `1 / 2 ≤ N`):
any Protocol 2 satisfying trace-distance correctness `ε_H` and trace-distance security `ε_D` with
expected number of test rounds `N ≥ 1 / 2` satisfies `1 / (4 * N) ≤ ε_H + ε_D`. -/
theorem composable_tradeoff (π : GeneralVDQCProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecureAgainst S εD)
    (hN : 1 / 2 ≤ π.expectedRounds) :
    1 / (4 * π.expectedRounds) ≤ εH + εD := by
  let N := π.expectedRounds
  have hN_pos : 0 < N := by linarith
  let t : ℝ := 1 / (2 * N)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (by positivity)]
    linarith
  let α : ℝ := 2 * Real.arcsin t
  have hsin : Real.sin (α / 2) = t := by
    have harg : α / 2 = Real.arcsin t := by dsimp only [α]; ring
    rw [harg, Real.sin_arcsin (by linarith) ht1]
  have habs : |Real.sin (α / 2)| = t := by rw [hsin, abs_of_nonneg ht0]
  have hangle := π.composable_tradeoff_of_angle hS hH hD α
  rw [habs] at hangle
  change t * (1 - N * t) ≤ εH + εD at hangle
  have heval : t * (1 - N * t) = 1 / (4 * N) := by
    dsimp only [t]
    field_simp [hN_pos.ne']
    ring
  linarith

/-- **Theorem 4** specialized to security against all CPTP server attacks. -/
theorem composable_tradeoff_of_allAttacks (π : GeneralVDQCProtocol)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecure εD)
    (hN : 1 / 2 ≤ π.expectedRounds) :
    1 / (4 * π.expectedRounds) ≤ εH + εD :=
  π.composable_tradeoff (hasPhaseAttackAccess_univ π.k π.hk) hH hD hN

end GeneralVDQCProtocol

end Protocol2

end Papers.arxiv_2603_09368
