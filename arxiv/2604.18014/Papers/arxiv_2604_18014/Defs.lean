module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Quantum Streaming Shannon Entropy Estimation (`arXiv:2604.18014`)

This module defines the mathematical carriers, models, and problem statements for
"Exponential quantum space advantage for Shannon entropy estimation in data streams"
(`arXiv:2604.18014`, Sections 2.1, 4.1, 4.2, and Supplemental Notes 1–4):

- **Empirical distribution and Shannon entropy** of a finite data stream (`empiricalPMF`,
  `streamEntropy`), reusing `Cslib.Probability.PMF.entropy` from `CslibFrontier`.
- **Suffix-count estimator** $X_q = \lambda_m(r_q) - \lambda_m(r_q - 1)$ (`suffixCount`, `lambdaM`,
  `suffixEstimator`, `streamSuffixEstimator`).
- **Multiplicative $(\varepsilon, \delta)$-approximation** (`IsApproxValue`, `IsApproxPMF`).
- **Quantum streaming model** (Section 2.1): multi-pass unitary streaming procedures
  (`QuantumStreamUnitary`, `QuantumStreamAlg`, `QuantumQueryOracle`) on finite-dimensional
  Hilbert spaces `EuclideanSpace ℂ ι` with qubit space bound `Fintype.card ι ≤ 2 ^ qubits`,
  measured via `Cslib.Quantum.measure`.
- **Gap Hamming Distance (`GHD`)** promise problem (Section 4.2 and Supplemental Note 4, Definition
  of GHD) on `Cslib.BitString m` via Mathlib's `hammingDist`.
-/

public section

namespace Papers.arxiv_2604_18014

open Finset

/-! ### Empirical distribution and Shannon entropy of a data stream -/

/-- The empirical probability mass function of a nonempty stream `A : List α` over a finite
alphabet `α`: each symbol `i` has mass `(A.count i : ℝ≥0∞) / A.length`. -/
noncomputable def empiricalPMF {α : Type*} [Fintype α] [DecidableEq α]
    (A : List α) (hA : A ≠ []) : PMF α :=
  PMF.ofFintype (fun i => ((A.count i : ENNReal) / (A.length : ENNReal))) <| by
    have hlen_pos : 0 < A.length := List.length_pos_of_ne_nil hA
    have hlen_ne : (A.length : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
    have hlen_top : (A.length : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top A.length
    rw [← ENNReal.sum_div, ← Nat.cast_sum]
    have hsum : ∑ i : α, A.count i = A.length := by
      have h1 : ∑ i ∈ A.toFinset, A.count i = A.length := by simp
      rw [← h1]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hi)
    rw [hsum, ENNReal.div_self hlen_ne hlen_top]

/-- The empirical probability of symbol `i` in a nonempty stream `A` is `A.count i / A.length`. -/
theorem empiricalPMF_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (A : List α) (hA : A ≠ []) (i : α) :
    (empiricalPMF A hA i).toReal = (A.count i : ℝ) / (A.length : ℝ) := by
  simp [empiricalPMF, ENNReal.toReal_div]

/-- The empirical Shannon entropy (in bits, base-2 logarithm) of a data stream `A : List α`
over a finite alphabet `α`, defined via `Cslib.Probability.PMF.entropy` on `empiricalPMF`
(and `0` for the empty stream). Corresponds to `H(p) = ∑ i, -p_i log₂ p_i` (`main.tex:154`). -/
noncomputable def streamEntropy {α : Type*} [Fintype α] [DecidableEq α] (A : List α) : ℝ :=
  if hA : A = [] then 0 else Cslib.Probability.PMF.entropy (empiricalPMF A hA)

/-- Explicit sum formula for `streamEntropy` on a nonempty stream:
`H(p) = ∑ i, -(m_i / m) * log₂ (m_i / m)`. -/
theorem streamEntropy_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) :
    streamEntropy A =
      ∑ i : α, -((A.count i : ℝ) / (A.length : ℝ)) *
        Real.logb 2 ((A.count i : ℝ) / (A.length : ℝ)) := by
  rw [streamEntropy, dite_eq_right hA, Cslib.Probability.PMF.entropy_eq_sum_surprisal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cslib.Probability.PMF.surprisal, empiricalPMF_apply_toReal]
  ring

/-- Equivalent positive-log form of `streamEntropy` on a nonempty stream:
`H(p) = (1 / m) * ∑ i, m_i * log₂ (m / m_i)`. -/
theorem streamEntropy_eq_div_sum {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) :
    streamEntropy A =
      (1 / (A.length : ℝ)) *
        ∑ i : α, (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
  rw [streamEntropy_eq_sum hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : A.count i = 0
  · simp [hc]
  · have hcp : (0 : ℝ) < (A.count i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have hlp : (0 : ℝ) < (A.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hA)
    rw [Real.logb_div hcp.ne' hlp.ne', Real.logb_div hlp.ne' hcp.ne']
    ring

/-- The empirical Shannon entropy of any stream is nonnegative. -/
theorem streamEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α] (A : List α) :
    0 ≤ streamEntropy A := by
  by_cases hA : A = []
  · simp [streamEntropy, hA]
  · rw [streamEntropy, dite_eq_right hA]
    exact Cslib.Probability.PMF.entropy_nonneg _

/-! ### Multiplicative `(ε, δ)`-approximation -/

/-- A real number `vHat` is an `ε`-multiplicative approximation of `v` when
`(1 - ε) * v ≤ vHat ≤ (1 + ε) * v` (`main.tex:139`). -/
def IsApproxValue (ε v vHat : ℝ) : Prop :=
  (1 - ε) * v ≤ vHat ∧ vHat ≤ (1 + ε) * v

/-- Equivalent absolute-error characterization of `IsApproxValue` for `v ≥ 0`. -/
theorem isApproxValue_iff_abs_le {ε v vHat : ℝ} :
    IsApproxValue ε v vHat ↔ |vHat - v| ≤ ε * v := by
  rw [IsApproxValue, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A distribution `μ : PMF ℝ` outputs an `(ε, δ)`-approximation of `v` if the probability of
failing `IsApproxValue ε v` is at most `δ` (`main.tex:139`). -/
def IsApproxPMF (ε δ v : ℝ) (μ : PMF ℝ) : Prop :=
  (μ.toOuterMeasure {vHat | ¬ IsApproxValue ε v vHat}).toReal ≤ δ

/-- Characterization of `IsApproxPMF` as a failure probability bound. -/
theorem isApproxPMF_iff {ε δ v : ℝ} {μ : PMF ℝ} :
    IsApproxPMF ε δ v μ ↔
      (μ.toOuterMeasure {vHat | ¬ IsApproxValue ε v vHat}).toReal ≤ δ :=
  Iff.rfl

/-! ### Suffix-count estimator `X_q` (Section 4.1.1, `main.tex:231-238`) -/

/-- The helper function `λ_m(r) = r * log₂ (m / r)` for `r > 0` and `λ_m(0) = 0`
(`main.tex:235`). -/
noncomputable def lambdaM (m r : ℕ) : ℝ :=
  if r = 0 then 0 else (r : ℝ) * Real.logb 2 ((m : ℝ) / (r : ℝ))

@[simp] theorem lambdaM_zero (m : ℕ) : lambdaM m 0 = 0 := by
  simp [lambdaM]

theorem lambdaM_of_pos {m r : ℕ} (hr : 0 < r) :
    lambdaM m r = (r : ℝ) * Real.logb 2 ((m : ℝ) / (r : ℝ)) := by
  simp [lambdaM, hr.ne']

/-- The telescoping difference `X(m, r) = λ_m(r) - λ_m(r - 1)` (`main.tex:233`). -/
noncomputable def suffixEstimator (m r : ℕ) : ℝ :=
  lambdaM m r - lambdaM m (r - 1)

/-- Expanding `suffixEstimator` as a difference of `lambdaM` values. -/
theorem suffixEstimator_eq_sub (m r : ℕ) :
    suffixEstimator m r = lambdaM m r - lambdaM m (r - 1) := by
  rfl

/-- For a stream `A` of length `m` and 0-indexed position `q : Fin m`, `suffixCount A q` is the
number `r_q` of occurrences of `A[q]` in the suffix starting at `q` (`main.tex:232`). -/
def suffixCount {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) : ℕ :=
  (A.drop q.val).count (A[q.val])

/-- Explicit formula for `suffixCount A q` as a suffix list count. -/
theorem suffixCount_eq_drop_count {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) :
    suffixCount A q = (A.drop q.val).count (A[q.val]) := by
  rfl

/-- The random variable `X_q = X(m, r_q)` associated with position `q : Fin A.length` in stream `A`
(`main.tex:233-235`). -/
noncomputable def streamSuffixEstimator {α : Type*} [DecidableEq α]
    (A : List α) (q : Fin A.length) : ℝ :=
  suffixEstimator A.length (suffixCount A q)

/-- Evaluating `streamSuffixEstimator A q` via `suffixEstimator` and `suffixCount`. -/
theorem streamSuffixEstimator_eq {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) :
    streamSuffixEstimator A q = suffixEstimator A.length (suffixCount A q) := by
  rfl

/-! ### Quantum Streaming Model (Section 2.1, `main.tex:158-170`) -/

/-- A multi-pass **quantum streaming unitary** over alphabet `α` on a finite-dimensional
workspace `EuclideanSpace ℂ ι` (`main.tex:158-170`). In each of `passes` sequential passes over a
stream of length `streamLen`, arriving item `x_j` at index `j` triggers a unitary transformation
`stepUnitary p j x_j`, followed by a pass-boundary unitary `postPass p`. -/
structure QuantumStreamUnitary (α ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Number of sequential passes over the data stream. -/
  passes : ℕ
  /-- Length of streams processed by this circuit. -/
  streamLen : ℕ
  /-- Number of qubits in the quantum workspace (`Fintype.card ι ≤ 2 ^ qubits`). -/
  qubits : ℕ
  /-- Qubit capacity bound. -/
  card_le_two_pow : Fintype.card ι ≤ 2 ^ qubits
  /-- Unitary applied when stream item `x` arrives at position `j` during pass `p`. -/
  stepUnitary : Fin passes → Fin streamLen → α →
    (EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
  /-- Local unitary applied at the end of pass `p`. -/
  postPass : Fin passes → (EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)

namespace QuantumStreamUnitary

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fold a list of step indices `0, ..., k - 1` of pass `p` over stream `A : Fin streamLen → α`
onto a quantum state `ψ`. -/
noncomputable def runPassPrefix (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) : (k : ℕ) → k ≤ U.streamLen →
    (EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
  | 0, _ => LinearIsometry.id
  | k + 1, hk =>
      (U.stepUnitary p ⟨k, hk⟩ (A ⟨k, hk⟩)).comp (U.runPassPrefix p A k (Nat.le_of_succ_le hk))

/-- The total linear isometry (unitary) of a single pass `p` over stream `A`. -/
noncomputable def runPass (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (U.postPass p).comp (U.runPassPrefix p A U.streamLen le_rfl)

/-- Fold passes `0, ..., k - 1` over stream `A`. -/
noncomputable def runPassesPrefix (U : QuantumStreamUnitary α ι)
    (A : Fin U.streamLen → α) : (k : ℕ) → k ≤ U.passes →
    (EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
  | 0, _ => LinearIsometry.id
  | k + 1, hk =>
      (U.runPass ⟨k, hk⟩ A).comp (U.runPassesPrefix A k (Nat.le_of_succ_le hk))

/-- The total unitary operator executed by `U` across all `U.passes` passes over stream `A`. -/
noncomputable def run (U : QuantumStreamUnitary α ι) (A : Fin U.streamLen → α) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  U.runPassesPrefix A U.passes le_rfl

/-- Applying `runPassPrefix` preserves norm since every step is a linear isometry. -/
theorem norm_run (U : QuantumStreamUnitary α ι) (A : Fin U.streamLen → α)
    (ψ : EuclideanSpace ℂ ι) : ‖U.run A ψ‖ = ‖ψ‖ :=
  (U.run A).norm_map ψ

theorem runPassPrefix_zero (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) (h0 : 0 ≤ U.streamLen) :
    U.runPassPrefix p A 0 h0 = LinearIsometry.id := by
  rfl

theorem runPassPrefix_succ (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) (k : ℕ) (hk : k + 1 ≤ U.streamLen) :
    U.runPassPrefix p A (k + 1) hk =
      (U.stepUnitary p ⟨k, hk⟩ (A ⟨k, hk⟩)).comp
        (U.runPassPrefix p A k (Nat.le_of_succ_le hk)) := by
  rfl

theorem runPass_eq_postPass_comp (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) :
    U.runPass p A = (U.postPass p).comp (U.runPassPrefix p A U.streamLen le_rfl) := by
  rfl

theorem runPassesPrefix_zero (U : QuantumStreamUnitary α ι)
    (A : Fin U.streamLen → α) (h0 : 0 ≤ U.passes) :
    U.runPassesPrefix A 0 h0 = LinearIsometry.id := by
  rfl

theorem runPassesPrefix_succ (U : QuantumStreamUnitary α ι)
    (A : Fin U.streamLen → α) (k : ℕ) (hk : k + 1 ≤ U.passes) :
    U.runPassesPrefix A (k + 1) hk =
      (U.runPass ⟨k, hk⟩ A).comp (U.runPassesPrefix A k (Nat.le_of_succ_le hk)) := by
  rfl

theorem run_eq_runPassesPrefix (U : QuantumStreamUnitary α ι) (A : Fin U.streamLen → α) :
    U.run A = U.runPassesPrefix A U.passes le_rfl := by
  rfl

theorem runPassPrefix_congr (U : QuantumStreamUnitary α ι) (p : Fin U.passes)
    (A : Fin U.streamLen → α) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ U.streamLen) (hk₂ : k₂ ≤ U.streamLen)
    (h : k₁ = k₂) :
    U.runPassPrefix p A k₁ hk₁ = U.runPassPrefix p A k₂ hk₂ := by
  subst h; rfl

theorem runPassesPrefix_congr (U : QuantumStreamUnitary α ι) (A : Fin U.streamLen → α)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ U.passes) (hk₂ : k₂ ≤ U.passes) (h : k₁ = k₂) :
    U.runPassesPrefix A k₁ hk₁ = U.runPassesPrefix A k₂ hk₂ := by
  subst h; rfl

end QuantumStreamUnitary

/-- A **quantum streaming algorithm** (`main.tex:158-170`): prepares a normalized initial state on
`qubits` qubits, executes a multi-pass `QuantumStreamUnitary` over the stream, measures in the
computational basis (`Cslib.Quantum.measure`), and maps the outcome via `decode`. -/
structure QuantumStreamAlg (α ι β : Type*) [Fintype ι] [DecidableEq ι]
    extends QuantumStreamUnitary α ι where
  /-- Initial normalized quantum state. -/
  initState : EuclideanSpace ℂ ι
  /-- Normalization of the initial state. -/
  norm_initState : ‖initState‖ = 1
  /-- Classical readout map from measured computational basis state to output. -/
  decode : ι → β

namespace QuantumStreamAlg

variable {α ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The final quantum state after all streaming passes on `A`. -/
noncomputable def finalState (Q : QuantumStreamAlg α ι β) (A : Fin Q.streamLen → α) :
    EuclideanSpace ℂ ι :=
  Q.run A Q.initState

/-- The final quantum state has unit norm. -/
theorem norm_finalState (Q : QuantumStreamAlg α ι β) (A : Fin Q.streamLen → α) :
    ‖Q.finalState A‖ = 1 := by
  rw [finalState, Q.norm_run, Q.norm_initState]

/-- The output distribution produced by measuring `finalState` and applying `decode`. -/
noncomputable def outputPMF (Q : QuantumStreamAlg α ι β) (A : Fin Q.streamLen → α) : PMF β :=
  (Cslib.Quantum.measure (Q.finalState A) (Q.norm_finalState A)).map Q.decode

theorem finalState_eq_run (Q : QuantumStreamAlg α ι β) (A : Fin Q.streamLen → α) :
    Q.finalState A = Q.run A Q.initState := by
  rfl

theorem outputPMF_eq_measure_map (Q : QuantumStreamAlg α ι β) (A : Fin Q.streamLen → α) :
    Q.outputPMF A =
      (Cslib.Quantum.measure (Q.finalState A) (Q.norm_finalState A)).map Q.decode := by
  rfl

end QuantumStreamAlg

/-- **Definition 1 (Quantum Oracle `O`, `main.tex:242-248`)**: a unitary operator `op` on a
finite-dimensional register `Fin m × ιAnc × ιVal` with `Fintype.card (Fin m × ιAnc × ιVal) ≤
2 ^ qubits`, together with an injective encoding `encodeVal` of real estimator values and a
distinguished zero state `(ancZero, valZero)`, satisfying
`op |q, ancZero, valZero⟩ = |q, ancZero, encodeVal q⟩` for every position `q : Fin m`. -/
structure QuantumQueryOracle (m : ℕ) (ιAnc ιVal : Type*)
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal] where
  /-- The underlying real-valued random variable `X_q` indexed by `q : Fin m`. -/
  val : Fin m → ℝ
  /-- Number of qubits used by the oracle workspace. -/
  qubits : ℕ
  /-- Qubit capacity bound. -/
  card_le_two_pow : Fintype.card (Fin m × ιAnc × ιVal) ≤ 2 ^ qubits
  /-- Distinguished zero ancilla basis state. -/
  ancZero : ιAnc
  /-- Distinguished zero output basis state. -/
  valZero : ιVal
  /-- Basis state encoding `val q` in the output register. -/
  encodePos : Fin m → ιVal
  /-- Decoder recovering `val q` from the output register basis state. -/
  decodeVal : ιVal → ℝ
  /-- Faithful decoding of encoded values. -/
  decode_encodePos : ∀ q : Fin m, decodeVal (encodePos q) = val q
  /-- Unitary oracle operator `O`. -/
  op : EuclideanSpace ℂ (Fin m × ιAnc × ιVal) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m × ιAnc × ιVal)
  /-- Action `O |q, 0, 0⟩ = |q, 0, X_q⟩`. -/
  op_ket : ∀ q : Fin m,
    op (Cslib.Quantum.ket (q, ancZero, valZero)) =
      Cslib.Quantum.ket (q, ancZero, encodePos q)

/-! ### Gap Hamming Distance (Section 4.2 & Supplemental Note 4, `main.tex:337-345, 856-869`) -/

/-- The "near" promise region of Gap Hamming Distance on `m`-bit strings:
`d(x, y) ≤ m / 2 - √m` (`main.tex:341, 864`). -/
def ghdNear (m : ℕ) (x y : Cslib.BitString m) : Prop :=
  (hammingDist x y : ℝ) ≤ (m : ℝ) / 2 - Real.sqrt m

/-- Characterization of `ghdNear`. -/
theorem ghdNear_iff {m : ℕ} {x y : Cslib.BitString m} :
    ghdNear m x y ↔ (hammingDist x y : ℝ) ≤ (m : ℝ) / 2 - Real.sqrt m :=
  Iff.rfl

/-- The "far" promise region of Gap Hamming Distance on `m`-bit strings:
`d(x, y) ≥ m / 2 + √m` (`main.tex:342, 865`). -/
def ghdFar (m : ℕ) (x y : Cslib.BitString m) : Prop :=
  (m : ℝ) / 2 + Real.sqrt m ≤ (hammingDist x y : ℝ)

/-- Characterization of `ghdFar`. -/
theorem ghdFar_iff {m : ℕ} {x y : Cslib.BitString m} :
    ghdFar m x y ↔ (m : ℝ) / 2 + Real.sqrt m ≤ (hammingDist x y : ℝ) :=
  Iff.rfl

/-- The Gap Hamming Distance (`GHD`) promise relation on `m`-bit strings (`main.tex:863-867`):
`false` represents `"near"` and `true` represents `"far"`; inputs outside `ghdNear ∪ ghdFar`
accept either answer. -/
def ghdRel (m : ℕ) (x y : Cslib.BitString m) (b : Bool) : Prop :=
  (ghdNear m x y → b = false) ∧ (ghdFar m x y → b = true)

/-- Characterization of `ghdRel`. -/
theorem ghdRel_iff {m : ℕ} {x y : Cslib.BitString m} {b : Bool} :
    ghdRel m x y b ↔ (ghdNear m x y → b = false) ∧ (ghdFar m x y → b = true) :=
  Iff.rfl

/-- The promise regions `ghdNear m` and `ghdFar m` are disjoint for every `m > 0`. -/
theorem not_ghdNear_and_ghdFar {m : ℕ} (hm : 0 < m) (x y : Cslib.BitString m) :
    ¬ (ghdNear m x y ∧ ghdFar m x y) := by
  rintro ⟨hnear, hfar⟩
  rw [ghdNear] at hnear
  rw [ghdFar] at hfar
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  linarith

end Papers.arxiv_2604_18014
