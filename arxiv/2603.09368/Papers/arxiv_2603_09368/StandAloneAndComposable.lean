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

public import Papers.arxiv_2603_09368.ChannelsAndCombs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Cut-and-Choose VDQC Protocol 1, Stand-Alone Security (Theorem 1), and Composable Security (Theorem
2)

This module formalizes Section 2 (Protocol 1 and the acceptance-probability gap bound) and
Section 3 (Definition 1, Theorem 1, and Theorem 2) of `arXiv:2603.09368` ("Verified delegated
quantum computation requires techniques beyond cut-and-choose" by Fabian Wiesner and Anna Pappa).

## Main definitions

* `ServerAttack`: a round-wise CPTP server strategy mapping each delegated unitary `U ∈ U(ℂ^{2^k})`
  to a `QuantumChannel` on `k` qubits, including `ServerAttack.honest`, `ServerAttack.prePhase`
  (applying `I_2^{\otimes (k - 1)} ⊗ P(α)` before `U`), `ServerAttack.postPhase` (after `U`), and
  `HasPhaseAttackAccess`.
* `CutAndChooseProtocol`: **Protocol 1**, parameterized by `k ≥ 1`, round
  distribution `Ω`, trap unitaries `T_i`, pure trap inputs `χ_i`, and binary accept/reject POVM
  `{μ_{k,n}(0), 1 - μ_{k,n}(0)}`.
* `CutAndChooseProtocol.IsStandAloneCorrect` / `IsStandAloneSecureAgainst` / `IsStandAloneSecure`:
  fidelity-based stand-alone correctness and security (**Definition 1**).
* `CutAndChooseProtocol.IsComposableCorrect` / `IsComposableSecureAgainst` / `IsComposableSecure`:
  trace-distance correctness and security (`\eqref{eq:TDHon}`, `\eqref{eq:TDDis}`).

## Main results

* `CutAndChooseProtocol.phaseAttack_overallAcceptProb_diff_le`: Section 2 preparation
  (`\eqref{eq:prep_end}`), `|p_H - p_D| ≤ √(1 - (1 - sin (α / 2) ^ 2) ^ N)` for all `N ≥ 0` and
  all `α ∈ ℝ`.
* `CutAndChooseProtocol.standAlone_tradeoff_of_angle`, `standAlone_tradeoff_sharp`, and
  `standAlone_tradeoff`: **Theorem 1**, showing `ε_H + ε_D ≥ 4 / (27 N) ≥
  1 / (7 N)` for all `N ≥ 1` (and the exact angle-dependent bound for all `N ≥ 0`).
* `CutAndChooseProtocol.composable_tradeoff_of_angle` and `composable_tradeoff`: **Theorem 2**,
  showing `ε_H + ε_D ≥ 1 / (4 √N)` for all `N ≥ 1` (and the exact
  angle-dependent bound for all `N ≥ 0`).
-/

public section

namespace Papers.arxiv_2603_09368

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Round-wise server strategies and phase-gate attacks -/

section ServerAttacks

/-- A round-wise quantum server strategy on `k` qubits: for each delegated unitary `U ∈ U(ℂ^{2^k})`,
the server executes a CPTP channel `A U`. -/
abbrev ServerAttack (k : ℕ) : Type :=
  Matrix.unitaryGroup (QubitBasis k) ℂ → QuantumChannel (QubitBasis k) (QubitBasis k)

namespace ServerAttack

/-- The honest server executes every delegated unitary `U` faithfully. -/
def honest (k : ℕ) : ServerAttack k :=
  fun U => QuantumChannel.unitary U.1 U.2

/-- The i.i.d. pre-unitary phase attack: applies `I_2^{\otimes (k - 1)} ⊗ P(α)` to the input
before executing the delegated unitary `U`. -/
noncomputable def prePhase (k : ℕ) (hk : 0 < k) (α : ℝ) : ServerAttack k :=
  fun U => QuantumChannel.unitary (U.1 * lastQubitPhaseGate k hk α)
    (mul_mem U.2 (lastQubitPhaseGate_mem_unitaryGroup k hk α))

/-- The i.i.d. post-unitary phase attack: applies `I_2^{\otimes (k - 1)} ⊗ P(α)` to the output
after executing the delegated unitary `U`. -/
noncomputable def postPhase (k : ℕ) (hk : 0 < k) (α : ℝ) : ServerAttack k :=
  fun U => QuantumChannel.unitary (lastQubitPhaseGate k hk α * U.1)
    (mul_mem (lastQubitPhaseGate_mem_unitaryGroup k hk α) U.2)

/-- Parameterized last-qubit phase attack (`after = false` for before `U`, `after = true` for
after `U`). -/
noncomputable def phaseAttack (k : ℕ) (hk : 0 < k) (after : Bool) (α : ℝ) : ServerAttack k :=
  if after then postPhase k hk α else prePhase k hk α

/-- Applying either pre- or post-unitary `P(α)` attack to `U = 1` on `|+⟩^{\otimes k}` yields
`pureState (plusPhaseTensor k hk α)`. -/
theorem phaseAttack_one_plusTensor (k : ℕ) (hk : 0 < k) (after : Bool) (α : ℝ) :
    (phaseAttack k hk after α (1 : Matrix.unitaryGroup (QubitBasis k) ℂ)).apply
        (pureState (plusTensor k)) =
      pureState (plusPhaseTensor k hk α) := by
  have happly :
      (phaseAttack k hk after α (1 : Matrix.unitaryGroup (QubitBasis k) ℂ)).apply
          (pureState (plusTensor k)) =
        densityConj (lastQubitPhaseGate k hk α) (pureState (plusTensor k)) := by
    cases after
    · simp only [phaseAttack, Bool.false_eq_true, ↓reduceIte, prePhase,
        QuantumChannel.unitary_apply, Submonoid.coe_one, Matrix.one_mul, densityConj_apply]
    · simp only [phaseAttack, ↓reduceIte, postPhase, QuantumChannel.unitary_apply,
        Submonoid.coe_one, Matrix.mul_one, densityConj_apply]
  rw [happly, densityConj_pureState, lastQubitPhaseGate_mulVec_plusTensor]

/-- On `U = 1`, the honest server leaves `|+⟩^{\otimes k}` unchanged. -/
theorem honest_one_plusTensor (k : ℕ) :
    (honest k (1 : Matrix.unitaryGroup (QubitBasis k) ℂ)).apply (pureState (plusTensor k)) =
      pureState (plusTensor k) := by
  simp [honest, QuantumChannel.unitary_apply]

/-- The honest server applies the delegated unitary `U` by conjugation. -/
theorem honest_apply (k : ℕ) (U : Matrix.unitaryGroup (QubitBasis k) ℂ)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (honest k U).apply ρ = densityConj U.1 ρ := by
  simp [honest, QuantumChannel.unitary_apply, densityConj_apply]

/-- On `U = 1`, the honest server acts as the identity channel. -/
theorem honest_one_eq_id (k : ℕ) :
    honest k (1 : Matrix.unitaryGroup (QubitBasis k) ℂ) = QuantumChannel.id (QubitBasis k) :=
  QuantumChannel.unitary_one_eq_id

/-- Diamond-distance bound between the honest server and a last-qubit phase attack on any unitary
`T` (`arXiv:2603.09368`, Appendix A.1, lines 515–542). -/
theorem diamondDistance_honest_phaseAttack_le (k : ℕ) (hk : 0 < k) (after : Bool) (α : ℝ)
    (T : Matrix.unitaryGroup (QubitBasis k) ℂ) :
    diamondDistance (honest k T) (phaseAttack k hk after α T) ≤ |Real.sin (α / 2)| := by
  have h := diamondDistance_unitary_lastQubitPhase_le hk α T.1 T.2 after
  cases after
  · simpa only [honest, phaseAttack, Bool.false_eq_true, ↓reduceIte, prePhase] using h
  · simpa only [honest, phaseAttack, ↓reduceIte, postPhase] using h

end ServerAttack

/-- A class of server attacks `S` provides last-qubit phase-attack access if the server can apply
`I_2^{\otimes (k - 1)} ⊗ P(α)` for arbitrary `α ∈ ℝ` either before or after the delegated unitary
(`arXiv:2603.09368`, Section 2, lines 191–195 & Theorem 3, line 551). -/
@[expose] def HasPhaseAttackAccess (k : ℕ) (hk : 0 < k) (S : Set (ServerAttack k)) : Prop :=
  (∀ α : ℝ, ServerAttack.prePhase k hk α ∈ S) ∨ (∀ α : ℝ, ServerAttack.postPhase k hk α ∈ S)

/-- Phase-attack access guarantees that for each angle `α`, at least one of the pre- or post-unitary
phase attacks belongs to `S`. -/
theorem HasPhaseAttackAccess.exists_phaseAttack_mem {k : ℕ} {hk : 0 < k}
    {S : Set (ServerAttack k)} (hS : HasPhaseAttackAccess k hk S) (α : ℝ) :
    ∃ after : Bool, ServerAttack.phaseAttack k hk after α ∈ S := by
  rcases hS with hpre | hpost
  · exact ⟨false, by simpa [ServerAttack.phaseAttack] using hpre α⟩
  · exact ⟨true, by simpa [ServerAttack.phaseAttack] using hpost α⟩

/-- The set of all CPTP server attacks satisfies `HasPhaseAttackAccess`. -/
theorem hasPhaseAttackAccess_univ (k : ℕ) (hk : 0 < k) :
    HasPhaseAttackAccess k hk Set.univ :=
  Or.inl fun _ => trivial

end ServerAttacks

/-! ### Protocol 1: Separable pure-state cut-and-choose VDQC -/

section Protocol1

/-- **Protocol 1** (`arXiv:2603.09368`): a cut-and-choose verifiable delegated
quantum computation protocol with `k ≥ 1` qubits, test-round distribution `Ω : ℕ → [0, 1]`,
uniform output round `ℓ ∈ {1, ..., n + 1}`, separable pure-state traps `(T_i, χ_i)`, and binary
accept/reject POVM `{μ_{k,n}(0), 1 - μ_{k,n}(0)}`. -/
structure CutAndChooseProtocol where
  /-- Number of qubits `k ≥ 1` of the delegated computation. -/
  k : ℕ
  /-- At least one qubit (`k ∈ ℕ₊`). -/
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
  /-- Trap unitaries `T_i ∈ U(ℂ^{2^k})` generated by `Θ_{k,n}(i)` for `i ∈ Fin (n + 1)`. -/
  trapUnitary : (n : ℕ) → Fin (n + 1) → Matrix.unitaryGroup (QubitBasis k) ℂ
  /-- Pure trap inputs `χ_i ∈ S(ℂ^{2^k})` generated by `Θ_{k,n}(i)` for `i ∈ Fin (n + 1)`. -/
  trapState : (n : ℕ) → Fin (n + 1) → EuclideanSpace ℂ (QubitBasis k)
  /-- Each trap input `χ_i` is a unit vector. -/
  trapState_norm : ∀ n i, ‖trapState n i‖ = 1
  /-- Binary accept/reject POVM `{μ_{k,n}(0), 1 - μ_{k,n}(0)}` (`false` = accept). -/
  meas : (n : ℕ) → POVM Bool (RegBasis k n)

namespace CutAndChooseProtocol

/-- Expected number of test rounds `N = ∑' n, n * Ω(n)`. -/
@[expose] noncomputable def expectedRounds (π : CutAndChooseProtocol) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * π.roundDist n

/-- Expected number of test rounds is nonnegative. -/
theorem expectedRounds_nonneg (π : CutAndChooseProtocol) : 0 ≤ π.expectedRounds :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (π.roundDist_nonneg n)

/-- Joint output state of the `n` test rounds `i ≠ ℓ` when the server plays strategy `A`. -/
@[expose] noncomputable def testOutput (π : CutAndChooseProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : Matrix (RegBasis π.k n) (RegBasis π.k n) ℂ :=
  tensorMatrix fun j : Fin n =>
    (A (π.trapUnitary n (ℓ.succAbove j))).apply (pureState (π.trapState n (ℓ.succAbove j)))

/-- The joint test output state is a density matrix. -/
theorem isDensityMatrix_testOutput (π : CutAndChooseProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : IsDensityMatrix (π.testOutput A n ℓ) :=
  isDensityMatrix_tensorMatrix fun _ =>
    (A _).apply_isDensityMatrix (isDensityMatrix_pureState (π.trapState_norm n _))

/-- Acceptance probability `p_{(n,ℓ)}` for fixed `(n, ℓ)` under server strategy `A`. -/
@[expose] noncomputable def acceptProb (π : CutAndChooseProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : ℝ :=
  (π.meas n).densityProb (π.testOutput A n ℓ) false

/-- Round acceptance probabilities lie in `[0, 1]`. -/
theorem acceptProb_mem_Icc (π : CutAndChooseProtocol) (A : ServerAttack π.k)
    (n : ℕ) (ℓ : Fin (n + 1)) : π.acceptProb A n ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  have hdm := π.isDensityMatrix_testOutput A n ℓ
  refine ⟨(π.meas n).densityProb_nonneg hdm.posSemidef false, ?_⟩
  have hsum := (π.meas n).sum_densityProb (π.testOutput A n ℓ)
  rw [Fintype.sum_bool, hdm.trace_eq_one, Complex.one_re] at hsum
  have htrue := (π.meas n).densityProb_nonneg hdm.posSemidef true
  unfold acceptProb
  linarith

/-- Overall acceptance probability `p_A = ∑' n, (Ω(n)/(n+1)) ∑ ℓ, p_{(n,ℓ)}^A`
(`arXiv:2603.09368`, line 207). -/
@[expose] noncomputable def overallAcceptProb (π : CutAndChooseProtocol)
    (A : ServerAttack π.k) : ℝ :=
  ∑' n : ℕ, (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ

/-- Summability of the series defining `overallAcceptProb`. -/
theorem overallAcceptProb_summable (π : CutAndChooseProtocol) (A : ServerAttack π.k) :
    Summable fun n : ℕ =>
      (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) π.roundDist_summable
  · exact mul_nonneg (div_nonneg (π.roundDist_nonneg n) (by positivity))
      (Finset.sum_nonneg fun ℓ _ => (π.acceptProb_mem_Icc A n ℓ).1)
  · have hsum_le : ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ ≤ (n + 1 : ℝ) := by
      calc
        ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ ≤ ∑ _ℓ : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => (π.acceptProb_mem_Icc A n ℓ).2
        _ = (n + 1 : ℝ) := by simp
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc
      (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ
          ≤ (π.roundDist n / (n + 1 : ℝ)) * (n + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg (π.roundDist_nonneg n) hpos.le)
      _ = π.roundDist n := div_mul_cancel₀ _ hpos.ne'

/-- Overall acceptance probability lies in `[0, 1]`. -/
theorem overallAcceptProb_mem_Icc (π : CutAndChooseProtocol) (A : ServerAttack π.k) :
    π.overallAcceptProb A ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (div_nonneg (π.roundDist_nonneg n) (by positivity))
      (Finset.sum_nonneg fun ℓ _ => (π.acceptProb_mem_Icc A n ℓ).1), ?_⟩
  have hle (n : ℕ) :
      (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ ≤ π.roundDist n := by
    have hsum_le : ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ ≤ (n + 1 : ℝ) := by
      calc
        ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ ≤ ∑ _ℓ : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => (π.acceptProb_mem_Icc A n ℓ).2
        _ = (n + 1 : ℝ) := by simp
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc
      (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ
          ≤ (π.roundDist n / (n + 1 : ℝ)) * (n + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg (π.roundDist_nonneg n) hpos.le)
      _ = π.roundDist n := div_mul_cancel₀ _ hpos.ne'
  calc
    π.overallAcceptProb A ≤ ∑' n : ℕ, π.roundDist n :=
      (π.overallAcceptProb_summable A).tsum_le_tsum hle π.roundDist_summable
    _ = 1 := π.roundDist_tsum

/-- Overall acceptance probability is `0` when every round accepts with probability `0`. -/
theorem overallAcceptProb_eq_zero_of_acceptProb_eq_zero (π : CutAndChooseProtocol)
    (A : ServerAttack π.k) (h : ∀ n ℓ, π.acceptProb A n ℓ = 0) :
    π.overallAcceptProb A = 0 := by
  unfold overallAcceptProb
  simp [h]

/-- Overall acceptance probability is `1` when every round accepts with probability `1`. -/
theorem overallAcceptProb_eq_one_of_acceptProb_eq_one (π : CutAndChooseProtocol)
    (A : ServerAttack π.k) (h : ∀ n ℓ, π.acceptProb A n ℓ = 1) :
    π.overallAcceptProb A = 1 := by
  unfold overallAcceptProb
  have hterm (n : ℕ) :
      (π.roundDist n / (n + 1 : ℝ)) * ∑ ℓ : Fin (n + 1), π.acceptProb A n ℓ = π.roundDist n := by
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    exact div_mul_cancel₀ _ hpos.ne'
  simp_rw [hterm]
  exact π.roundDist_tsum

/-- Average output state `ρ_A = p_A · embedAccept ((A U) ψ) + (1 - p_A) · |⊥⟩⟨⊥|` of Protocol 1
on input `(ψ, U)` under server strategy `A`. -/
@[expose] noncomputable def outputState (π : CutAndChooseProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k) :
    Matrix (OutputBasis π.k) (OutputBasis π.k) ℂ :=
  idealMixture (π.overallAcceptProb A) ((A U).apply ψ)

/-- Honest output state `ρ_H` of Protocol 1 on input `(ψ, U)`. -/
@[expose] noncomputable def honestOutputState (π : CutAndChooseProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) :
    Matrix (OutputBasis π.k) (OutputBasis π.k) ℂ :=
  π.outputState ψ U (ServerAttack.honest π.k)

/-- Honest output fidelity equals the honest acceptance probability `p_H`
(`arXiv:2603.09368`, equation (5)). -/
theorem fidelity_honestOutputState (π : CutAndChooseProtocol)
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

/-- Honest output trace distance equals `1 - p_H` (`arXiv:2603.09368`, line 381). -/
theorem traceDistance_honestOutputState (π : CutAndChooseProtocol)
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
theorem outputState_eq_idealMixture_zero (π : CutAndChooseProtocol)
    (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k)
    (h : π.overallAcceptProb A = 0) :
    π.outputState ψ U A = idealMixture 0 ((A U).apply ψ) := by
  simp only [outputState, h]

/-- The protocol output state is a density matrix whenever `ψ` is. -/
theorem isDensityMatrix_outputState (π : CutAndChooseProtocol)
    {ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ} (hψ : IsDensityMatrix ψ)
    (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ) (A : ServerAttack π.k) :
    IsDensityMatrix (π.outputState ψ U A) :=
  isDensityMatrix_idealMixture (π.overallAcceptProb_mem_Icc A).1
    (π.overallAcceptProb_mem_Icc A).2 ((A U).apply_isDensityMatrix hψ)

/-! ### Section 2 preparation: bounding `|p_H - p_D|` for the phase-gate attack -/

/-- Round-wise acceptance-probability gap (`arXiv:2603.09368`, lines 220 & 244):
`|p_{(n,ℓ)}^H - p_{(n,ℓ)}^D| ≤ √(1 - (cos (α / 2) ^ 2) ^ n)`. -/
theorem phaseAttack_acceptProb_diff_le (π : CutAndChooseProtocol) (after : Bool) (α : ℝ)
    (n : ℕ) (ℓ : Fin (n + 1)) :
    |π.acceptProb (ServerAttack.honest π.k) n ℓ -
        π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ| ≤
      Real.sqrt (1 - (Real.cos (α / 2) ^ 2) ^ n) := by
  let D := lastQubitPhaseGate π.k π.hk α
  let uH : Fin n → EuclideanSpace ℂ (QubitBasis π.k) := fun j =>
    (π.trapUnitary n (ℓ.succAbove j)).1.toEuclideanLin (π.trapState n (ℓ.succAbove j))
  let Tα : Fin n → Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ := fun j =>
    if after then D * (π.trapUnitary n (ℓ.succAbove j)).1
    else (π.trapUnitary n (ℓ.succAbove j)).1 * D
  let uD : Fin n → EuclideanSpace ℂ (QubitBasis π.k) := fun j =>
    (Tα j).toEuclideanLin (π.trapState n (ℓ.succAbove j))
  have hTα_mem (j : Fin n) : Tα j ∈ Matrix.unitaryGroup (QubitBasis π.k) ℂ := by
    cases after
    · exact mul_mem (π.trapUnitary n (ℓ.succAbove j)).2
        (lastQubitPhaseGate_mem_unitaryGroup π.k π.hk α)
    · exact mul_mem (lastQubitPhaseGate_mem_unitaryGroup π.k π.hk α)
        (π.trapUnitary n (ℓ.succAbove j)).2
  have huH_norm (j : Fin n) : ‖uH j‖ = 1 :=
    (norm_toEuclideanLin_of_mem_unitaryGroup (π.trapUnitary n (ℓ.succAbove j)).2 _).trans
      (π.trapState_norm n _)
  have huD_norm (j : Fin n) : ‖uD j‖ = 1 :=
    (norm_toEuclideanLin_of_mem_unitaryGroup (hTα_mem j) _).trans (π.trapState_norm n _)
  have htestH : π.testOutput (ServerAttack.honest π.k) n ℓ = pureState (tensorPureState uH) := by
    rw [← tensorMatrix_pureState]
    unfold testOutput ServerAttack.honest
    congr 1; funext j
    rw [QuantumChannel.unitary_apply, ← densityConj_apply, densityConj_pureState]
  have htestD : π.testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ =
      pureState (tensorPureState uD) := by
    rw [← tensorMatrix_pureState]
    unfold testOutput
    congr 1; funext j
    cases after
    · simp only [ServerAttack.phaseAttack, Bool.false_eq_true, ↓reduceIte, ServerAttack.prePhase,
        QuantumChannel.unitary_apply, ← densityConj_apply, densityConj_pureState, uD, Tα]
      rfl
    · simp only [ServerAttack.phaseAttack, ↓reduceIte, ServerAttack.postPhase,
        QuantumChannel.unitary_apply, ← densityConj_apply, densityConj_pureState, uD, Tα]
      rfl
  have hnH : ‖tensorPureState uH‖ = 1 := by
    rw [norm_tensorPureState]
    exact Finset.prod_eq_one fun j _ => huH_norm j
  have hnD : ‖tensorPureState uD‖ = 1 := by
    rw [norm_tensorPureState]
    exact Finset.prod_eq_one fun j _ => huD_norm j
  -- Holevo–Helstrom bound + exact pure-state trace distance.
  have hhel := (π.meas n).abs_sum_densityProb_sub_le_traceDistance {false}
    (π.isDensityMatrix_testOutput (ServerAttack.honest π.k) n ℓ)
    (π.isDensityMatrix_testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)
  simp only [Finset.sum_singleton] at hhel
  change |π.acceptProb (ServerAttack.honest π.k) n ℓ -
      π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ| ≤
    traceDistance (π.testOutput (ServerAttack.honest π.k) n ℓ)
      (π.testOutput (ServerAttack.phaseAttack π.k π.hk after α) n ℓ) at hhel
  rw [htestH, htestD, traceDistance_pureState hnH hnD, inner_tensorPureState, norm_prod,
    ← Finset.prod_pow] at hhel
  -- Lower bound each round overlap `‖⟪uH j, uD j⟫‖² ≥ cos (α / 2) ^ 2`.
  have hround (j : Fin n) : Real.cos (α / 2) ^ 2 ≤ ‖inner ℂ (uH j) (uD j)‖ ^ 2 := by
    have hD_diag : D = Matrix.diagonal (fun x : QubitBasis π.k =>
        if x ⟨π.k - 1, Nat.sub_lt π.hk Nat.one_pos⟩ then Complex.exp (Complex.I * α) else 1) := by
      ext x y
      by_cases hxy : x = y <;> simp [D, lastQubitPhaseGate_apply, hxy]
    cases after
    · have hTT : (π.trapUnitary n (ℓ.succAbove j)).1ᴴ * (π.trapUnitary n (ℓ.succAbove j)).1 = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (π.trapUnitary n (ℓ.succAbove j)).2
      have hin : inner ℂ (uH j) (uD j) =
          inner ℂ (π.trapState n (ℓ.succAbove j))
            (WithLp.toLp 2 (D *ᵥ (π.trapState n (ℓ.succAbove j)).ofLp)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm, dotProduct_comm _ (star (π.trapState n (ℓ.succAbove j)).ofLp)]
        change star ((π.trapUnitary n (ℓ.succAbove j)).1 *ᵥ (π.trapState n (ℓ.succAbove j)).ofLp) ⬝ᵥ
            (((π.trapUnitary n (ℓ.succAbove j)).1 * D) *ᵥ (π.trapState n (ℓ.succAbove j)).ofLp) = _
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.mul_assoc, hTT, Matrix.one_mul,
          ← dotProduct_mulVec]
      rw [hin, hD_diag]
      exact norm_inner_diagPhase_sq_ge_cos_sq
        (fun x : QubitBasis π.k => x ⟨π.k - 1, Nat.sub_lt π.hk Nat.one_pos⟩ = true) α
        (π.trapState n (ℓ.succAbove j)) (π.trapState_norm n _)
    · have hin : inner ℂ (uH j) (uD j) =
          inner ℂ (uH j) (WithLp.toLp 2 (D *ᵥ (uH j).ofLp)) := by
        congr 1
        ext x
        change ((D * (π.trapUnitary n (ℓ.succAbove j)).1) *ᵥ
            (π.trapState n (ℓ.succAbove j)).ofLp) x =
          (D *ᵥ ((π.trapUnitary n (ℓ.succAbove j)).1 *ᵥ (π.trapState n (ℓ.succAbove j)).ofLp)) x
        rw [mulVec_mulVec]
      rw [hin, hD_diag]
      exact norm_inner_diagPhase_sq_ge_cos_sq
        (fun x : QubitBasis π.k => x ⟨π.k - 1, Nat.sub_lt π.hk Nat.one_pos⟩ = true) α
        (uH j) (huH_norm j)
  have hprod_ge : (Real.cos (α / 2) ^ 2) ^ n ≤ ∏ j : Fin n, ‖inner ℂ (uH j) (uD j)‖ ^ 2 := by
    have hconst : (Real.cos (α / 2) ^ 2) ^ n = ∏ _j : Fin n, Real.cos (α / 2) ^ 2 := by simp
    rw [hconst]
    have hle : ∀ s : Finset (Fin n),
        ∏ _j ∈ s, Real.cos (α / 2) ^ 2 ≤ ∏ j ∈ s, ‖inner ℂ (uH j) (uD j)‖ ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hround a) ih
          (Finset.prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact hle Finset.univ
  exact hhel.trans (Real.sqrt_le_sqrt (by linarith))

/-- Section 2 preparation (`arXiv:2603.09368`, `\eqref{eq:prep_end}`, line 252):
`|p_H - p_D| ≤ √(1 - (1 - sin (α / 2) ^ 2) ^ N)` for every `N ≥ 0` and every `α ∈ ℝ`. -/
theorem phaseAttack_overallAcceptProb_diff_le (π : CutAndChooseProtocol) (after : Bool) (α : ℝ) :
    |π.overallAcceptProb (ServerAttack.honest π.k) -
        π.overallAcceptProb (ServerAttack.phaseAttack π.k π.hk after α)| ≤
      Real.sqrt (1 - (1 - Real.sin (α / 2) ^ 2) ^ π.expectedRounds) := by
  let c : ℝ := Real.cos (α / 2) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := Real.cos_sq_le_one (α / 2)
  have hc_sin : c = 1 - Real.sin (α / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hsum_diff :
      π.overallAcceptProb (ServerAttack.honest π.k) -
          π.overallAcceptProb (ServerAttack.phaseAttack π.k π.hk after α) =
        ∑' n : ℕ, (π.roundDist n / (n + 1 : ℝ)) *
          ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ) := by
    unfold overallAcceptProb
    rw [← Summable.tsum_sub (π.overallAcceptProb_summable _) (π.overallAcceptProb_summable _)]
    refine tsum_congr fun n => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm_le (n : ℕ) :
      |(π.roundDist n / (n + 1 : ℝ)) *
          ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| ≤
        π.roundDist n * Real.sqrt (1 - c ^ n) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg (div_nonneg (π.roundDist_nonneg n) hpos.le)]
    have hsum_abs :
        |∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| ≤
          (n + 1 : ℝ) * Real.sqrt (1 - c ^ n) := by
      calc
        |∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
            ≤ ∑ ℓ : Fin (n + 1), |π.acceptProb (ServerAttack.honest π.k) n ℓ -
                π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ℓ : Fin (n + 1), Real.sqrt (1 - c ^ n) :=
              Finset.sum_le_sum fun ℓ _ => π.phaseAttack_acceptProb_diff_le after α n ℓ
        _ = (n + 1 : ℝ) * Real.sqrt (1 - c ^ n) := by simp
    calc
      (π.roundDist n / (n + 1 : ℝ)) *
          |∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
          ≤ (π.roundDist n / (n + 1 : ℝ)) * ((n + 1 : ℝ) * Real.sqrt (1 - c ^ n)) :=
            mul_le_mul_of_nonneg_left hsum_abs (div_nonneg (π.roundDist_nonneg n) hpos.le)
      _ = π.roundDist n * Real.sqrt (1 - c ^ n) := by field_simp [hpos.ne']
  have hsum_rhs : Summable fun n : ℕ => π.roundDist n * Real.sqrt (1 - c ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (π.roundDist_nonneg n) (Real.sqrt_nonneg _))
      (fun n => by
        have hle1 : Real.sqrt (1 - c ^ n) ≤ 1 :=
          Real.sqrt_le_one.mpr (by linarith [pow_nonneg hc0 n])
        nlinarith [π.roundDist_nonneg n])
      π.roundDist_summable
  have hsum_abs : Summable fun n : ℕ =>
      |(π.roundDist n / (n + 1 : ℝ)) *
        ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
          π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_rhs
  have htri :
      |π.overallAcceptProb (ServerAttack.honest π.k) -
          π.overallAcceptProb (ServerAttack.phaseAttack π.k π.hk after α)| ≤
        ∑' n : ℕ, π.roundDist n * Real.sqrt (1 - c ^ n) := by
    have hsum_norm : Summable fun n : ℕ =>
        ‖(π.roundDist n / (n + 1 : ℝ)) *
          ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
            π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)‖ := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    rw [hsum_diff]
    calc
      |∑' n : ℕ, (π.roundDist n / (n + 1 : ℝ)) *
            ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
              π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)|
          ≤ ∑' n : ℕ, |(π.roundDist n / (n + 1 : ℝ)) *
              ∑ ℓ : Fin (n + 1), (π.acceptProb (ServerAttack.honest π.k) n ℓ -
                π.acceptProb (ServerAttack.phaseAttack π.k π.hk after α) n ℓ)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, π.roundDist n * Real.sqrt (1 - c ^ n) :=
            hsum_abs.tsum_le_tsum hterm_le hsum_rhs
  have hjensen := jensen_sqrt_one_sub_rpow π.roundDist_nonneg π.roundDist_summable
    π.roundDist_tsum π.expectedRounds_summable hc0 hc1
  rw [← hc_sin]
  exact htri.trans hjensen

/-! ### Definition 1 & Theorem 1: Stand-alone fidelity-based security -/

/-- **Definition 1 (Correctness)** (`arXiv:2603.09368`):
for every input `ψ ∈ D(ℂ^{2^k})` and unitary `U ∈ U(ℂ^{2^k})`,
`F(ρ_H, U(ψ)) ≥ 1 - ε_H`. -/
@[expose] def IsStandAloneCorrect (π : CutAndChooseProtocol) (εH : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ),
      1 - εH ≤ fidelity (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ))

/-- **Definition 1 (Security against attack class `S`)** (`arXiv:2603.09368`):
for every input `ψ`, unitary `U`, and server attack `A ∈ S`,
`max_{p ∈ [0, 1]} F(ρ_D, p U(ψ) + (1 - p)|⊥⟩⟨⊥|) ≥ 1 - ε_D`. -/
@[expose] def IsStandAloneSecureAgainst (π : CutAndChooseProtocol)
    (S : Set (ServerAttack π.k)) (εD : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ), ∀ A ∈ S,
      1 - εD ≤ sSup ((fun p : ℝ =>
        fidelity (π.outputState ψ U A) (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1)

/-- **Definition 1 (Security against all CPTP server attacks)**. -/
@[expose] def IsStandAloneSecure (π : CutAndChooseProtocol) (εD : ℝ) : Prop :=
  π.IsStandAloneSecureAgainst Set.univ εD

/-- **Theorem 1 (angle-dependent trade-off, unrestricted `N ≥ 0`)**:
for every `α ∈ ℝ`, `sin (α / 2) ^ 2 * (1 - √(1 - (1 - sin (α / 2) ^ 2) ^ N)) ≤ ε_H + ε_D`
(`arXiv:2603.09368`, line 320). -/
theorem standAlone_tradeoff_of_angle (π : CutAndChooseProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (α : ℝ) :
    Real.sin (α / 2) ^ 2 *
        (1 - Real.sqrt (1 - (1 - Real.sin (α / 2) ^ 2) ^ π.expectedRounds)) ≤
      εH + εD := by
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
  have hchoose : ∃ after : Bool, ServerAttack.phaseAttack π.k π.hk after α ∈ S := by
    rcases hS with hpre | hpost
    · exact ⟨false, by simpa [ServerAttack.phaseAttack] using hpre α⟩
    · exact ⟨true, by simpa [ServerAttack.phaseAttack] using hpost α⟩
  obtain ⟨after, hmem⟩ := hchoose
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
  have h2 : Real.sin (α / 2) ^ 2 *
      (1 - Real.sqrt (1 - (1 - Real.sin (α / 2) ^ 2) ^ π.expectedRounds)) ≤
      Real.sin (α / 2) ^ 2 * (1 - |pH - pD|) := by
    nlinarith [hgap]
  exact h2.trans h1

/-- **Theorem 1 (sharp constant `4 / (27 N)`)** (`arXiv:2603.09368`, line 325):
when `N ≥ 1`, `4 / (27 * N) ≤ ε_H + ε_D`. -/
theorem standAlone_tradeoff_sharp (π : CutAndChooseProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (hN : 1 ≤ π.expectedRounds) :
    4 / (27 * π.expectedRounds) ≤ εH + εD := by
  let N := π.expectedRounds
  have hN_pos : 0 < N := by linarith
  let s : ℝ := 4 / (9 * N)
  have hs0 : 0 ≤ s := by positivity
  have hs_le_49 : s ≤ 4 / 9 := by
    have h1 : 9 ≤ 9 * N := by linarith
    have h2 : (4 : ℝ) / (9 * N) ≤ 4 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    exact h2
  have hs1 : s ≤ 1 := by linarith
  let α : ℝ := 2 * Real.arcsin (Real.sqrt s)
  have hsin_sq : Real.sin (α / 2) ^ 2 = s := by
    have harg : α / 2 = Real.arcsin (Real.sqrt s) := by dsimp only [α]; ring
    rw [harg, Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs1),
      Real.sq_sqrt hs0]
  have hangle := π.standAlone_tradeoff_of_angle hS hH hD α
  rw [hsin_sq] at hangle
  have hbern : 1 - N * s ≤ (1 - s) ^ N := one_sub_mul_le_rpow hs0 hs1 hN
  have hNs : N * s = 4 / 9 := by
    dsimp only [s]
    field_simp [hN_pos.ne']
  have hsqrt_le : Real.sqrt (1 - (1 - s) ^ N) ≤ 2 / 3 := by
    have hsub : 1 - (1 - s) ^ N ≤ (2 / 3 : ℝ) ^ 2 := by linarith [hbern, hNs]
    calc
      Real.sqrt (1 - (1 - s) ^ N) ≤ Real.sqrt ((2 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsub
      _ = 2 / 3 := Real.sqrt_sq (by norm_num)
  have hfinal : 4 / (27 * N) ≤ s * (1 - Real.sqrt (1 - (1 - s) ^ N)) := by
    calc
      4 / (27 * N) = s * (1 - 2 / 3) := by dsimp only [s]; ring
      _ ≤ s * (1 - Real.sqrt (1 - (1 - s) ^ N)) := by nlinarith
  exact hfinal.trans hangle

/-- **Theorem 1** (`arXiv:2603.09368`, line 280; repaired with `1 ≤ N`):
any `ε_H`-correct, `ε_D`-secure Protocol 1 with expected number of test rounds `N ≥ 1` satisfies
`1 / (7 * N) ≤ ε_H + ε_D`. -/
theorem standAlone_tradeoff (π : CutAndChooseProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecureAgainst S εD)
    (hN : 1 ≤ π.expectedRounds) :
    1 / (7 * π.expectedRounds) ≤ εH + εD := by
  have hsharp := π.standAlone_tradeoff_sharp hS hH hD hN
  have hN_pos : 0 < π.expectedRounds := by linarith
  have hcmp : 1 / (7 * π.expectedRounds) ≤ 4 / (27 * π.expectedRounds) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hcmp.trans hsharp

/-- **Theorem 1** specialized to security against all CPTP server attacks. -/
theorem standAlone_tradeoff_of_allAttacks (π : CutAndChooseProtocol)
    {εH εD : ℝ} (hH : π.IsStandAloneCorrect εH) (hD : π.IsStandAloneSecure εD)
    (hN : 1 ≤ π.expectedRounds) :
    1 / (7 * π.expectedRounds) ≤ εH + εD :=
  π.standAlone_tradeoff (hasPhaseAttackAccess_univ π.k π.hk) hH hD hN

/-! ### Composable trace-distance security & Theorem 2 -/

/-- Trace-distance correctness (`arXiv:2603.09368`, `\eqref{eq:TDHon}`):
`(1/2) ‖ρ_H - U(ψ)‖₁ ≤ ε_H` for every input `ψ` and unitary `U`. -/
@[expose] def IsComposableCorrect (π : CutAndChooseProtocol) (εH : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ),
      traceDistance (π.honestOutputState ψ U) (embedAccept (densityConj U.1 ψ)) ≤ εH

/-- Trace-distance security against attack class `S` (`arXiv:2603.09368`, `\eqref{eq:TDDis}`):
`min_{p ∈ [0, 1]} (1/2) ‖ρ_D - (p U(ψ) + (1 - p)|⊥⟩⟨⊥|)‖₁ ≤ ε_D`. -/
@[expose] def IsComposableSecureAgainst (π : CutAndChooseProtocol)
    (S : Set (ServerAttack π.k)) (εD : ℝ) : Prop :=
  ∀ (ψ : Matrix (QubitBasis π.k) (QubitBasis π.k) ℂ), IsDensityMatrix ψ →
    ∀ (U : Matrix.unitaryGroup (QubitBasis π.k) ℂ), ∀ A ∈ S,
      sInf ((fun p : ℝ =>
        traceDistance (π.outputState ψ U A) (idealMixture p (densityConj U.1 ψ))) ''
          Set.Icc 0 1) ≤ εD

/-- Trace-distance security against all CPTP server attacks. -/
@[expose] def IsComposableSecure (π : CutAndChooseProtocol) (εD : ℝ) : Prop :=
  π.IsComposableSecureAgainst Set.univ εD

/-- **Theorem 2 (angle-dependent trade-off, unrestricted `N ≥ 0`)**:
for every `α ∈ ℝ`, `|sin (α / 2)| * (1 - √(1 - (1 - sin (α / 2) ^ 2) ^ N)) ≤ ε_H + ε_D`
(`arXiv:2603.09368`, line 406). -/
theorem composable_tradeoff_of_angle (π : CutAndChooseProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecureAgainst S εD)
    (α : ℝ) :
    |Real.sin (α / 2)| *
        (1 - Real.sqrt (1 - (1 - Real.sin (α / 2) ^ 2) ^ π.expectedRounds)) ≤
      εH + εD := by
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
  have hchoose : ∃ after : Bool, ServerAttack.phaseAttack π.k π.hk after α ∈ S := by
    rcases hS with hpre | hpost
    · exact ⟨false, by simpa [ServerAttack.phaseAttack] using hpre α⟩
    · exact ⟨true, by simpa [ServerAttack.phaseAttack] using hpost α⟩
  obtain ⟨after, hmem⟩ := hchoose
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
  have h2 : |Real.sin (α / 2)| *
      (1 - Real.sqrt (1 - (1 - Real.sin (α / 2) ^ 2) ^ π.expectedRounds)) ≤
      |Real.sin (α / 2)| * (1 - |pH - pD|) := by
    nlinarith [hgap]
  exact h2.trans h1

/-- **Theorem 2** (`arXiv:2603.09368`, lines 365–376; repaired with `1 ≤ N`):
any Protocol 1 satisfying trace-distance correctness `ε_H` and trace-distance security `ε_D` with
expected number of test rounds `N ≥ 1` satisfies `1 / (4 * √N) ≤ ε_H + ε_D`. -/
theorem composable_tradeoff (π : CutAndChooseProtocol)
    {S : Set (ServerAttack π.k)} (hS : HasPhaseAttackAccess π.k π.hk S)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecureAgainst S εD)
    (hN : 1 ≤ π.expectedRounds) :
    1 / (4 * Real.sqrt π.expectedRounds) ≤ εH + εD := by
  let N := π.expectedRounds
  have hN_pos : 0 < N := by linarith
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge : 1 ≤ Real.sqrt N := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  let t : ℝ := 1 / (2 * Real.sqrt N)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (by positivity)]
    linarith
  let α : ℝ := 2 * Real.arcsin t
  have hsin : Real.sin (α / 2) = t := by
    have harg : α / 2 = Real.arcsin t := by dsimp only [α]; ring
    rw [harg, Real.sin_arcsin (by linarith) ht1]
  have habs_sin : |Real.sin (α / 2)| = t := by rw [hsin, abs_of_nonneg ht0]
  have ht_sq : t ^ 2 = 1 / (4 * N) := by
    dsimp only [t]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    ring
  have hangle := π.composable_tradeoff_of_angle hS hH hD α
  rw [habs_sin, hsin, ht_sq] at hangle
  have hbern : 1 - N * (1 / (4 * N)) ≤ (1 - 1 / (4 * N)) ^ N :=
    one_sub_mul_le_rpow (by positivity) (by
      rw [div_le_one (by positivity)]; linarith) hN
  have hN_mul : N * (1 / (4 * N)) = 1 / 4 := by field_simp [hN_pos.ne']
  have hsqrt_le : Real.sqrt (1 - (1 - 1 / (4 * N)) ^ N) ≤ 1 / 2 := by
    have hsub : 1 - (1 - 1 / (4 * N)) ^ N ≤ (1 / 2 : ℝ) ^ 2 := by linarith [hbern, hN_mul]
    calc
      Real.sqrt (1 - (1 - 1 / (4 * N)) ^ N) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsub
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hfinal : 1 / (4 * Real.sqrt N) ≤ t * (1 - Real.sqrt (1 - (1 - 1 / (4 * N)) ^ N)) := by
    calc
      1 / (4 * Real.sqrt N) = t * (1 - 1 / 2) := by dsimp only [t]; ring
      _ ≤ t * (1 - Real.sqrt (1 - (1 - 1 / (4 * N)) ^ N)) := by nlinarith
  exact hfinal.trans hangle

/-- **Theorem 2** specialized to security against all CPTP server attacks. -/
theorem composable_tradeoff_of_allAttacks (π : CutAndChooseProtocol)
    {εH εD : ℝ} (hH : π.IsComposableCorrect εH) (hD : π.IsComposableSecure εD)
    (hN : 1 ≤ π.expectedRounds) :
    1 / (4 * Real.sqrt π.expectedRounds) ≤ εH + εD :=
  π.composable_tradeoff (hasPhaseAttackAccess_univ π.k π.hk) hH hD hN

end CutAndChooseProtocol

end Protocol1

end Papers.arxiv_2603_09368
