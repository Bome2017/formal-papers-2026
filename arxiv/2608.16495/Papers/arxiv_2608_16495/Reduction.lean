module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16495.AdaptiveCircuit
public import Papers.arxiv_2608_16495.Communication
public import Papers.arxiv_2608_16495.FBB84
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gate lower bounds via reduction to `SMP*` (Section 4.2)

Formalization of Section 4.2 of Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for
loss-tolerant position verification* (`arXiv:2608.16495`), covering:

* `SlowQuantumFBB84Protocol` and `slow_quantum_reduction_to_smpStar`: Remark "Slow quantum
  information" (`main.tex:1020–1025`), reducing any first-round gate-bounded protocol acting on an
  arbitrary fixed tripartite state `ρ_{Q̄AB}` to an `SMP*` protocol.
* `GateBoundedFBB84Protocol`: standard `f`-BB84 protocol whose first-round channels are
  implemented by randomized adaptive circuits over a size-`4` gate set with mid-circuit
  single-qubit measurements.
* `reduction_to_smpStar` (**Theorem `thm:reduction`**, `main.tex:887–899`, with the sharp repaired
  non-strict inequality `ε' ≥ (E + 2s L) / (2s)`): gate-count reduction for ideal BB84 inputs.
* `reduction_imperfect_to_smpStar` (**Theorem `thm:reduction_imperfect`**, `main.tex:1029–1062`,
  with the sharp repaired non-strict inequality): gate-count reduction for `η`-ideal inputs.
* `innerProduct_gate_lower_bound` (**Corollary `corrolary:IPapplication`**, `main.tex:1066–1082`):
  `(log₂ q + 1)(2 C_G + C_M) ≥ n + 2 log₂(1 - 2 ε')` for `IP_n` on uniform inputs throughout the
  security region `ε(1 - L)/s + 2L + η/s < 1`.

## Main definitions

* `qubitConsEquiv`: canonical bijection `Bool × (Fin ancA → Bool) ≃ (Fin (ancA + 1) → Bool)`.
* `SlowQuantumFBB84Protocol`: gate-bounded protocol on an arbitrary fixed tripartite state
  `ρ_{Q̄AB}`, with its induced `SMP*` protocol `toSMPStarProtocol`.
* `GateBoundedFBB84Protocol`: gate-bounded `f`-BB84 protocol embedding into both `FBB84Protocol`
  and `SlowQuantumFBB84Protocol`.

## Main results

* `slow_quantum_reduction_to_smpStar`: Remark "Slow quantum information" (`main.tex:1020–1025`).
* `reduction_to_smpStar`: Theorem `thm:reduction` (`main.tex:887–899`, sharp `≤` form).
* `reduction_imperfect_to_smpStar`: Theorem `thm:reduction_imperfect` (`main.tex:1029–1062`).
* `innerProduct_gate_lower_bound`: Corollary `corrolary:IPapplication` (`main.tex:1066–1082`).
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Matrix, partial-trace, and reindexing utilities -/

private theorem posSemidef_trace_eq_ofReal {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : M.trace = (M.trace.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm

private theorem posSemidef_eq_zero_of_re_trace_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (htr : M.trace.re = 0) : M = 0 := by
  classical
  have htr0 : M.trace = 0 :=
    Complex.ext htr (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm
  have h0 := (hM.trace_mul_eq_zero_iff Matrix.PosSemidef.one).mp
    (by simpa only [Matrix.mul_one] using htr0)
  simpa only [Matrix.mul_one] using h0

private theorem trace_mul_partialTraceLeft {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (O : Matrix κ κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (O * partialTraceLeft ρ).trace = (((1 : Matrix ι ι ℂ) ⊗ₖ O) * ρ).trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.mul_sum]
  have hinner (i : ι) (k : κ) :
      (∑ j : ι, ∑ l : κ, if i = j then O k l * ρ (j, l) (i, k) else 0) =
        ∑ l : κ, O k l * ρ (i, l) (i, k) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hj]
    · simp
  simp_rw [hinner]
  calc ∑ k : κ, ∑ l : κ, ∑ i : ι, O k l * ρ (i, l) (i, k)
      = ∑ k : κ, ∑ i : ι, ∑ l : κ, O k l * ρ (i, l) (i, k) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ k : κ, ∑ l : κ, O k l * ρ (i, l) (i, k) := Finset.sum_comm

private theorem trace_reindex_same {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun a => M a a)

private theorem submatrix_mul_conjTranspose_eq_reindex {α β γ δ : Type*}
    [Fintype γ] [Fintype δ]
    (e₁ : α ≃ β) (e₂ : γ ≃ δ) (A : Matrix α δ ℂ) (ρ : Matrix γ γ ℂ) :
    (A.submatrix e₁.symm e₂) * ρ * (A.submatrix e₁.symm e₂)ᴴ =
      Matrix.reindex e₁ e₁ (A * Matrix.reindex e₂ e₂ ρ * Aᴴ) := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Finset.sum_mul]
  rw [← e₂.sum_comp fun d₂ =>
    ∑ d₁ : δ, A (e₁.symm b₁) d₁ * ρ (e₂.symm d₁) (e₂.symm d₂) * star (A (e₁.symm b₂) d₂)]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  rw [← e₂.sum_comp fun d₁ =>
    A (e₁.symm b₁) d₁ * ρ (e₂.symm d₁) (e₂.symm (e₂ g₂)) * star (A (e₁.symm b₂) (e₂ g₂))]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  simp only [Equiv.symm_apply_apply]

/-- Canonical bijection prepending the input qubit `Q` (`Bool`) onto `ancA` ancilla qubits
(`Fin ancA → Bool`) to form an `(ancA + 1)`-qubit register (`Fin (ancA + 1) → Bool`). -/
def qubitConsEquiv (ancA : ℕ) : Bool × (Fin ancA → Bool) ≃ (Fin (ancA + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun s := (s 0, Fin.tail s)
  left_inv := fun ⟨b, s⟩ => Prod.ext (by simp) (by funext i; simp)
  right_inv s := Fin.cons_self_tail s

/-- Action of `qubitConsEquiv`. -/
theorem qubitConsEquiv_apply (ancA : ℕ) (b : Bool) (s : Fin ancA → Bool) :
    qubitConsEquiv ancA (b, s) = Fin.cons b s := by rfl

/-- Inverse action of `qubitConsEquiv`. -/
theorem qubitConsEquiv_symm_apply (ancA : ℕ) (s : Fin (ancA + 1) → Bool) :
    (qubitConsEquiv ancA).symm s = (s 0, Fin.tail s) := by rfl

/-! ### Slow quantum information protocol model (`main.tex:1020–1025`) -/

/-- A first-round gate-bounded quantum protocol acting on an arbitrary fixed tripartite initial
state `ρ_{Q̄AB}` independent of `(x, y)` (Remark "Slow quantum information",
`main.tex:1020–1025`). Standard `f`-BB84 protocols embed into this structure with
`ρ_{Q̄AB} = |Φ⁺⟩⟨Φ⁺|_{Q̄Q} ⊗ Ψ_{AB}` via `GateBoundedFBB84Protocol.toSlowQuantum`. -/
structure SlowQuantumFBB84Protocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Number of qubits acted on by Alice's first-round circuit. -/
  qA : ℕ
  /-- Number of qubits acted on by Bob's first-round circuit. -/
  qB : ℕ
  /-- System kept by Alice after round 1 (`M_0`). -/
  ιM₀ : Type
  /-- `Fintype` instance for `ιM₀`. -/
  [fintypeM₀ : Fintype ιM₀]
  /-- `DecidableEq` instance for `ιM₀`. -/
  [decEqM₀ : DecidableEq ιM₀]
  [nonemptyM₀ : Nonempty ιM₀]
  /-- System sent by Alice to Bob after round 1 (`M_0'`). -/
  ιM₀' : Type
  /-- `Fintype` instance for `ιM₀'`. -/
  [fintypeM₀' : Fintype ιM₀']
  /-- `DecidableEq` instance for `ιM₀'`. -/
  [decEqM₀' : DecidableEq ιM₀']
  [nonemptyM₀' : Nonempty ιM₀']
  /-- System sent by Bob to Alice after round 1 (`M_1`). -/
  ιM₁ : Type
  /-- `Fintype` instance for `ιM₁`. -/
  [fintypeM₁ : Fintype ιM₁]
  /-- `DecidableEq` instance for `ιM₁`. -/
  [decEqM₁ : DecidableEq ιM₁]
  [nonemptyM₁ : Nonempty ιM₁]
  /-- System kept by Bob after round 1 (`M_1'`). -/
  ιM₁' : Type
  /-- `Fintype` instance for `ιM₁'`. -/
  [fintypeM₁' : Fintype ιM₁']
  /-- `DecidableEq` instance for `ιM₁'`. -/
  [decEqM₁' : DecidableEq ιM₁']
  [nonemptyM₁' : Nonempty ιM₁']
  /-- Routing bijection splitting Alice's `qA` qubits into `M_0 × M_0'`. -/
  routeA : (Fin qA → Bool) ≃ ιM₀ × ιM₀'
  /-- Routing bijection splitting Bob's `qB` qubits into `M_1 × M_1'`. -/
  routeB : (Fin qB → Bool) ≃ ιM₁ × ιM₁'
  /-- Fixed tripartite initial state `ρ_{Q̄AB}` independent of `(x, y)`. -/
  initState : Matrix (Bool × ((Fin qA → Bool) × (Fin qB → Bool)))
    (Bool × ((Fin qA → Bool) × (Fin qB → Bool))) ℂ
  /-- `initState` is a density matrix. -/
  isDensityMatrix_init : IsDensityMatrix initState
  /-- Fixed gate set of size `4` consisting of single- and two-qubit unitaries. -/
  gateSet : Fin 4 → GateOp
  /-- Alice's first-round schedule of gates and single-qubit measurements. -/
  schedA : List StepKind
  /-- Bob's first-round schedule of gates and single-qubit measurements. -/
  schedB : List StepKind
  /-- Alice's first-round randomized adaptive circuit on input `x`. -/
  aliceCircuit : BitString n → RandomizedAdaptiveCircuit qA gateSet schedA
  /-- Bob's first-round randomized adaptive circuit on input `y`. -/
  bobCircuit : BitString n → RandomizedAdaptiveCircuit qB gateSet schedB
  /-- Alice's second-round three-outcome POVM on `M = M_0 × M_1`. -/
  alicePOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀ × ιM₁)
  /-- Bob's second-round three-outcome POVM on `M' = M_0' × M_1'`. -/
  bobPOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀' × ιM₁')

namespace SlowQuantumFBB84Protocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeM₀ (P : SlowQuantumFBB84Protocol f) : Fintype P.ιM₀ := P.fintypeM₀
instance instDecEqM₀ (P : SlowQuantumFBB84Protocol f) : DecidableEq P.ιM₀ := P.decEqM₀
instance instNonemptyM₀ (P : SlowQuantumFBB84Protocol f) : Nonempty P.ιM₀ := P.nonemptyM₀
instance instFintypeM₀' (P : SlowQuantumFBB84Protocol f) : Fintype P.ιM₀' := P.fintypeM₀'
instance instDecEqM₀' (P : SlowQuantumFBB84Protocol f) : DecidableEq P.ιM₀' := P.decEqM₀'
instance instNonemptyM₀' (P : SlowQuantumFBB84Protocol f) : Nonempty P.ιM₀' := P.nonemptyM₀'
instance instFintypeM₁ (P : SlowQuantumFBB84Protocol f) : Fintype P.ιM₁ := P.fintypeM₁
instance instDecEqM₁ (P : SlowQuantumFBB84Protocol f) : DecidableEq P.ιM₁ := P.decEqM₁
instance instNonemptyM₁ (P : SlowQuantumFBB84Protocol f) : Nonempty P.ιM₁ := P.nonemptyM₁
instance instFintypeM₁' (P : SlowQuantumFBB84Protocol f) : Fintype P.ιM₁' := P.fintypeM₁'
instance instDecEqM₁' (P : SlowQuantumFBB84Protocol f) : DecidableEq P.ιM₁' := P.decEqM₁'
instance instNonemptyM₁' (P : SlowQuantumFBB84Protocol f) : Nonempty P.ιM₁' := P.nonemptyM₁'

/-- Total number of first-round gates `C_G` across Alice and Bob. -/
def totalGates (P : SlowQuantumFBB84Protocol f) : ℕ :=
  numGates P.schedA + numGates P.schedB

/-- Total number of first-round single-qubit measurements `C_M` across Alice and Bob. -/
def totalMeas (P : SlowQuantumFBB84Protocol f) : ℕ :=
  numMeas P.schedA + numMeas P.schedB

/-- Combined routing equivalence from `A × B` to `M × M' = (M_0 × M_1) × (M_0' × M_1')`. -/
def routeEquiv (P : SlowQuantumFBB84Protocol f) :
    ((Fin P.qA → Bool) × (Fin P.qB → Bool)) ≃ ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')) :=
  (P.routeA.prodCongr P.routeB).trans (Equiv.prodProdProdComm P.ιM₀ P.ιM₀' P.ιM₁ P.ιM₁')

/-- Tripartite routing equivalence `Q̄ × (A × B) ≃ Q̄ × (M × M')`. -/
def fullRouteEquiv (P : SlowQuantumFBB84Protocol f) :
    (Bool × ((Fin P.qA → Bool) × (Fin P.qB → Bool))) ≃
      (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))) :=
  (Equiv.refl Bool).prodCongr P.routeEquiv

/-- Mid-protocol state `ρ^{x,y}_{Q̄MM'}` after Alice and Bob apply their first-round adaptive
circuits and route systems to `M × M'`. -/
noncomputable def midState (P : SlowQuantumFBB84Protocol f) (x y : BitString n) :
    Matrix (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')))
      (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))) ℂ :=
  ∑ ωtA : (P.aliceCircuit x).Ω × Transcript P.qA P.gateSet P.schedA,
    ∑ ωtB : (P.bobCircuit y).Ω × Transcript P.qB P.gateSet P.schedB,
      let K := (1 : Matrix Bool Bool ℂ) ⊗ₖ
        ((P.aliceCircuit x).krausOp ωtA ⊗ₖ (P.bobCircuit y).krausOp ωtB)
      Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv (K * P.initState * Kᴴ)

/-- Per-input correctness probability `C_{x,y}` in the purified view. -/
noncomputable def correctProbAt (P : SlowQuantumFBB84Protocol f) (x y : BitString n) : ℝ :=
  bb84CorrectProb (f x y) (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y)

/-- Per-input joint-loss probability `L_{x,y}` in the purified view. -/
noncomputable def lossProbAt (P : SlowQuantumFBB84Protocol f) (x y : BitString n) : ℝ :=
  bb84LossProb (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y)

/-- Per-input error probability `E_{x,y} = 1 - C_{x,y} - L_{x,y}` in the purified view. -/
noncomputable def errorProbAt (P : SlowQuantumFBB84Protocol f) (x y : BitString n) : ℝ :=
  bb84ErrorProb (f x y) (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y)

/-- Average correctness probability `C` under input distribution `μ`. -/
noncomputable def correctProb (P : SlowQuantumFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.correctProbAt xy.1 xy.2

/-- Average joint-loss probability `L` under input distribution `μ`. -/
noncomputable def lossProb (P : SlowQuantumFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.lossProbAt xy.1 xy.2

/-- Average error probability `E = 1 - C - L` under input distribution `μ`. -/
noncomputable def errorProb (P : SlowQuantumFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  1 - P.correctProb μ - P.lossProb μ

/-- `errorProb` equals the `μ`-expectation of `errorProbAt`. -/
theorem errorProb_eq_sum (P : SlowQuantumFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    P.errorProb μ =
      ∑ xy : BitString n × BitString n, (μ xy).toReal * P.errorProbAt xy.1 xy.2 := by
  have hμ : ∑ xy : BitString n × BitString n, (μ xy).toReal = 1 := by
    have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
      simpa only [tsum_fintype] using μ.tsum_coe
    have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
      fun xy _ => μ.apply_ne_top xy
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
  have hpoint (xy : BitString n × BitString n) :
      P.errorProbAt xy.1 xy.2 = 1 - P.correctProbAt xy.1 xy.2 - P.lossProbAt xy.1 xy.2 := by
    dsimp only [errorProbAt, correctProbAt, lossProbAt]
    linarith [bb84ErrorProb_add_correct_add_loss (f xy.1 xy.2) (P.midState xy.1 xy.2)
      (P.alicePOVM xy.1 xy.2) (P.bobPOVM xy.1 xy.2)]
  dsimp only [errorProb, correctProb, lossProb]
  simp_rw [hpoint, mul_sub, mul_one, Finset.sum_sub_distrib, hμ]

/-! #### Post-selected transcript states and induced `SMP*` protocol -/

/-- Unnormalized post-selected state `op(t_A, t_B) ρ_{Q̄AB} op(t_A, t_B)ᴴ` routed to
`Q̄ × (M × M')`. Depends only on `(t_A, t_B)` and the fixed initial state, never on `(x, y)`
(`main.tex:908`). -/
noncomputable def rawPostState (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    Matrix (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')))
      (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))) ℂ :=
  let K := (1 : Matrix Bool Bool ℂ) ⊗ₖ (transcriptOp tA ⊗ₖ transcriptOp tB)
  Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv (K * P.initState * Kᴴ)

/-- `rawPostState tA tB` is positive semidefinite. -/
theorem rawPostState_posSemidef (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    (P.rawPostState tA tB).PosSemidef := by
  dsimp only [rawPostState]
  have h1 := P.isDensityMatrix_init.posSemidef.mul_mul_conjTranspose_same
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (transcriptOp tA ⊗ₖ transcriptOp tB))
  simpa only [Matrix.reindex_apply] using h1.submatrix P.fullRouteEquiv.symm

/-- Trace weight `w(t_A, t_B) = Tr(rawPostState t_A t_B)` of transcript pair `(t_A, t_B)`. -/
noncomputable def rawWeight (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) : ℝ :=
  (P.rawPostState tA tB).trace.re

/-- `rawWeight tA tB ≥ 0`. -/
theorem rawWeight_nonneg (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    0 ≤ P.rawWeight tA tB := by
  dsimp only [rawWeight]
  have h := re_trace_mul_nonneg Matrix.PosSemidef.one (P.rawPostState_posSemidef tA tB)
  simpa only [Matrix.one_mul] using h

/-- Normalized post-selected density matrix `ρ_{Q̄MM'}(t_A, t_B)` computed classically by the `SMP*`
referee from `(t_A, t_B)` (`main.tex:908`). On zero-probability transcripts (`rawWeight = 0`),
defaults to the routed initial state so `postState` is always a valid density matrix. -/
noncomputable def postState (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    Matrix (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')))
      (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))) ℂ :=
  if P.rawWeight tA tB = 0 then
    Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv P.initState
  else
    (((P.rawWeight tA tB)⁻¹ : ℝ) : ℂ) • P.rawPostState tA tB

/-- `postState tA tB` is a density matrix for every transcript pair `(tA, tB)`. -/
theorem postState_isDensityMatrix (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    IsDensityMatrix (P.postState tA tB) := by
  dsimp only [postState]
  split_ifs with hw
  · exact isDensityMatrix_reindex P.isDensityMatrix_init P.fullRouteEquiv
  · have hw_pos : 0 < P.rawWeight tA tB :=
      lt_of_le_of_ne (P.rawWeight_nonneg tA tB) (Ne.symm hw)
    refine ⟨posSemidef_ofReal_smul (P.rawPostState_posSemidef tA tB) (by positivity), ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul,
      posSemidef_trace_eq_ofReal (P.rawPostState_posSemidef tA tB), ← Complex.ofReal_mul]
    change (((P.rawWeight tA tB)⁻¹ * P.rawWeight tA tB : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ hw, Complex.ofReal_one]

/-- Weighting `postState tA tB` by `rawWeight tA tB` always recovers `rawPostState tA tB`,
including when `rawWeight tA tB = 0`. -/
theorem rawWeight_smul_postState (P : SlowQuantumFBB84Protocol f)
    (tA : Transcript P.qA P.gateSet P.schedA)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    ((P.rawWeight tA tB : ℝ) : ℂ) • P.postState tA tB = P.rawPostState tA tB := by
  dsimp only [postState]
  split_ifs with hw
  · rw [hw, Complex.ofReal_zero, zero_smul]
    exact (posSemidef_eq_zero_of_re_trace_eq_zero (P.rawPostState_posSemidef tA tB) hw).symm
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one, one_smul]

/-- The `SMP*` protocol constructed from `P` (`main.tex:901–971`): Alice and Bob share
`Tr_{Q̄}(initState)`, run their local first-round circuits to sample transcripts `(t_A, t_B)`,
and the referee outputs `true` with probability
`1/2 + (Z⁰_opt(postState tA tB) - Z¹_opt(postState tA tB)) / (4 s)`. -/
@[expose] noncomputable def toSMPStarProtocol (P : SlowQuantumFBB84Protocol f) :
    SMPStarProtocol f where
  ιA := Fin P.qA → Bool
  ιB := Fin P.qB → Bool
  M_A := Transcript P.qA P.gateSet P.schedA
  nonemptyMA := (P.aliceCircuit (fun _ => false)).nonempty_transcript
  M_B := Transcript P.qB P.gateSet P.schedB
  nonemptyMB := (P.bobCircuit (fun _ => false)).nonempty_transcript
  state := partialTraceLeft P.initState
  isDensityMatrix := P.isDensityMatrix_init.partialTraceLeft
  alicePOVM x := (P.aliceCircuit x).transcriptPOVM
  bobPOVM y := (P.bobCircuit y).transcriptPOVM
  refProb tA tB :=
    1 / 2 + (zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB)) / (4 * bb84SinSq)
  refProb_nonneg tA tB := by
    have hσ := P.postState_isDensityMatrix tA tB
    have h0 := zOpt_nonneg false hσ
    have h1 := zOpt_le_two_mul_bb84SinSq true hσ
    have hs := bb84SinSq_pos
    have hdiv : -(1 / 2 : ℝ) ≤
        (zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB)) / (4 * bb84SinSq) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  refProb_le_one tA tB := by
    have hσ := P.postState_isDensityMatrix tA tB
    have h0 := zOpt_le_two_mul_bb84SinSq false hσ
    have h1 := zOpt_nonneg true hσ
    have hs := bb84SinSq_pos
    have hdiv :
        (zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB)) / (4 * bb84SinSq) ≤
          1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- Exact factorized formula for the `SMP*` transcript probability `Pr[t_A, t_B | x, y]`. -/
theorem toSMPStarProtocol_msgProb (P : SlowQuantumFBB84Protocol f) (x y : BitString n)
    (tA : Transcript P.qA P.gateSet P.schedA) (tB : Transcript P.qB P.gateSet P.schedB) :
    P.toSMPStarProtocol.msgProb x y tA tB =
      (P.aliceCircuit x).consistencyWeight tA *
        (P.bobCircuit y).consistencyWeight tB * P.rawWeight tA tB := by
  let αA := (P.aliceCircuit x).consistencyWeight tA
  let αB := (P.bobCircuit y).consistencyWeight tB
  let O := ((transcriptOp tA)ᴴ * transcriptOp tA) ⊗ₖ ((transcriptOp tB)ᴴ * transcriptOp tB)
  have hkr : (P.aliceCircuit x).transcriptPOVM.effect tA ⊗ₖ
      (P.bobCircuit y).transcriptPOVM.effect tB = ((αA * αB : ℝ) : ℂ) • O := by
    rw [RandomizedAdaptiveCircuit.transcriptPOVM_effect,
      RandomizedAdaptiveCircuit.transcriptPOVM_effect]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, O]
    ring
  have htr : (O * partialTraceLeft P.initState).trace = (P.rawPostState tA tB).trace := by
    rw [trace_mul_partialTraceLeft]
    dsimp only [rawPostState]
    rw [trace_reindex_same]
    let K := (1 : Matrix Bool Bool ℂ) ⊗ₖ (transcriptOp tA ⊗ₖ transcriptOp tB)
    have hKK : (1 : Matrix Bool Bool ℂ) ⊗ₖ O = Kᴴ * K := by
      dsimp only [K, O]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul]
    rw [hKK]
    exact (Matrix.trace_mul_cycle K P.initState Kᴴ).symm
  rw [SMPStarProtocol.msgProb_eq_trace P.toSMPStarProtocol x y tA tB]
  change (((P.aliceCircuit x).transcriptPOVM.effect tA ⊗ₖ
      (P.bobCircuit y).transcriptPOVM.effect tB) * partialTraceLeft P.initState).trace.re = _
  rw [hkr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Exact convex decomposition of `P.midState x y` as the mixture of the input-independent
post-selected states `P.postState tA tB` weighted by `P.toSMPStarProtocol.msgProb x y tA tB`. -/
theorem midState_eq_convex_sum_postState (P : SlowQuantumFBB84Protocol f) (x y : BitString n) :
    P.midState x y =
      ∑ tA : Transcript P.qA P.gateSet P.schedA,
        ∑ tB : Transcript P.qB P.gateSet P.schedB,
          ((P.toSMPStarProtocol.msgProb x y tA tB : ℝ) : ℂ) • P.postState tA tB := by
  dsimp only [midState]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hswap :
      (∑ tA : Transcript P.qA P.gateSet P.schedA,
        ∑ ωA : (P.aliceCircuit x).Ω,
          ∑ ωB : (P.bobCircuit y).Ω,
            ∑ tB : Transcript P.qB P.gateSet P.schedB,
              Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv
                ((((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB))) *
                  P.initState) *
                 ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB)))ᴴ)) =
      ∑ tA : Transcript P.qA P.gateSet P.schedA,
        ∑ tB : Transcript P.qB P.gateSet P.schedB,
          ∑ ωA : (P.aliceCircuit x).Ω,
            ∑ ωB : (P.bobCircuit y).Ω,
              Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv
                ((((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB))) *
                  P.initState) *
                 ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ
                    (P.bobCircuit y).krausOp (ωB, tB)))ᴴ) := by
    refine Finset.sum_congr rfl fun tA _ => ?_
    have hinner (ωA : (P.aliceCircuit x).Ω) :
        (∑ ωB : (P.bobCircuit y).Ω,
          ∑ tB : Transcript P.qB P.gateSet P.schedB,
            Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv
              ((((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB))) *
                P.initState) *
               ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB)))ᴴ)) =
        ∑ tB : Transcript P.qB P.gateSet P.schedB,
          ∑ ωB : (P.bobCircuit y).Ω,
            Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv
              ((((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB))) *
                P.initState) *
               ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB)))ᴴ) :=
      Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun tA _ => Finset.sum_congr rfl fun tB _ => ?_
  have hterm (ωA : (P.aliceCircuit x).Ω) (ωB : (P.bobCircuit y).Ω) :
      Matrix.reindex P.fullRouteEquiv P.fullRouteEquiv
        ((((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB))) *
          P.initState) *
         ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((P.aliceCircuit x).krausOp (ωA, tA) ⊗ₖ (P.bobCircuit y).krausOp (ωB, tB)))ᴴ) =
      (((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ) *
        ((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ)) •
      (if ((P.aliceCircuit x).circuit ωA).consistent tA then
        (((Real.sqrt ((P.bobCircuit y).dist ωB).toReal : ℝ) : ℂ) *
          ((Real.sqrt ((P.bobCircuit y).dist ωB).toReal : ℝ) : ℂ)) •
        (if ((P.bobCircuit y).circuit ωB).consistent tB then P.rawPostState tA tB else 0)
      else 0) := by
    rw [RandomizedAdaptiveCircuit.krausOp_eq_smul_ite,
      RandomizedAdaptiveCircuit.krausOp_eq_smul_ite]
    set sA : ℂ := ((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ)
    set sB : ℂ := ((Real.sqrt ((P.bobCircuit y).dist ωB).toReal : ℝ) : ℂ)
    have hconjA : star sA = sA := by simp [sA, Complex.conj_ofReal]
    have hconjB : star sB = sB := by simp [sB, Complex.conj_ofReal]
    by_cases hA : ((P.aliceCircuit x).circuit ωA).consistent tA <;>
      by_cases hB : ((P.bobCircuit y).circuit ωB).consistent tB
    · simp only [hA, hB, ↓reduceIte]
      have hK : (1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((sA • transcriptOp tA) ⊗ₖ (sB • transcriptOp tB)) =
          (sA * sB) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (transcriptOp tA ⊗ₖ transcriptOp tB)) := by
        ext ⟨b₁, p₁, q₁⟩ ⟨b₂, p₂, q₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hK, Matrix.conjTranspose_smul, star_mul', hconjA, hconjB, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      ext i j
      simp only [rawPostState, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  simp_rw [hterm]
  have hinner (ωA : (P.aliceCircuit x).Ω) :
      ∑ ωB : (P.bobCircuit y).Ω,
        (((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ) *
          ((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ)) •
        (if ((P.aliceCircuit x).circuit ωA).consistent tA then
          (((Real.sqrt ((P.bobCircuit y).dist ωB).toReal : ℝ) : ℂ) *
            ((Real.sqrt ((P.bobCircuit y).dist ωB).toReal : ℝ) : ℂ)) •
          (if ((P.bobCircuit y).circuit ωB).consistent tB then P.rawPostState tA tB else 0)
        else 0) =
      (((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ) *
        ((Real.sqrt ((P.aliceCircuit x).dist ωA).toReal : ℝ) : ℂ)) •
      (if ((P.aliceCircuit x).circuit ωA).consistent tA then
        (((P.bobCircuit y).consistencyWeight tB : ℝ) : ℂ) • P.rawPostState tA tB
      else 0) := by
    rw [← Finset.smul_sum]
    congr 1
    by_cases hA : ((P.aliceCircuit x).circuit ωA).consistent tA
    · simp only [hA, ↓reduceIte]
      exact (P.bobCircuit y).sum_krausOp_quad_factor tB (P.rawPostState tA tB)
    · simp [hA]
  simp_rw [hinner]
  rw [(P.aliceCircuit x).sum_krausOp_quad_factor tA
      ((((P.bobCircuit y).consistencyWeight tB : ℝ) : ℂ) • P.rawPostState tA tB),
    smul_smul, ← P.rawWeight_smul_postState tA tB, smul_smul,
    P.toSMPStarProtocol_msgProb x y tA tB, Complex.ofReal_mul, Complex.ofReal_mul]

/-- Expectation identity (`main.tex:988–999`):
`Z^θ(midState x y) = E_{t_A, t_B}[Z^θ(postState)]`. -/
theorem zVal_midState_eq_expectation (P : SlowQuantumFBB84Protocol f) (x y : BitString n)
    (θ : Bool) :
    zVal θ (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y) =
      ∑ tA : Transcript P.qA P.gateSet P.schedA,
        ∑ tB : Transcript P.qB P.gateSet P.schedB,
          P.toSMPStarProtocol.msgProb x y tA tB *
            zVal θ (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) := by
  have hsum_prob : ∑ p : Transcript P.qA P.gateSet P.schedA × Transcript P.qB P.gateSet P.schedB,
      P.toSMPStarProtocol.msgProb x y p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact P.toSMPStarProtocol.sum_msgProb x y
  have hmid : P.midState x y =
      ∑ p : Transcript P.qA P.gateSet P.schedA × Transcript P.qB P.gateSet P.schedB,
        ((P.toSMPStarProtocol.msgProb x y p.1 p.2 : ℝ) : ℂ) • P.postState p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    exact P.midState_eq_convex_sum_postState x y
  rw [hmid, zVal_sum_smul θ _ hsum_prob, Fintype.sum_prod_type]

/-- Per-input winning probability bound (`main.tex:1006, 1010`):
`P.toSMPStarProtocol.successProbAt x y ≥ 1 - (E_{x,y} + 2s L_{x,y}) / (2s)`. -/
theorem toSMPStarProtocol_successProbAt_ge (P : SlowQuantumFBB84Protocol f) (x y : BitString n) :
    1 - (P.errorProbAt x y + 2 * bb84SinSq * P.lossProbAt x y) / (2 * bb84SinSq) ≤
      P.toSMPStarProtocol.successProbAt x y := by
  have hs : 0 < bb84SinSq := bb84SinSq_pos
  have hpoint (tA : Transcript P.qA P.gateSet P.schedA)
      (tB : Transcript P.qB P.gateSet P.schedB) :
      1 - zVal (f x y) (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) / (2 * bb84SinSq) ≤
        if f x y then P.toSMPStarProtocol.refProb tA tB
        else 1 - P.toSMPStarProtocol.refProb tA tB := by
    have hσ := P.postState_isDensityMatrix tA tB
    have hmoe := two_mul_bb84SinSq_le_zOpt_add hσ
    have hopt := zOpt_le_zVal (f x y) hσ (P.alicePOVM x y) (P.bobPOVM x y)
    dsimp only [toSMPStarProtocol]
    cases hf : f x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hf] at hopt
      have hnum : 2 * bb84SinSq -
          2 * zVal false (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) ≤
          zOpt true (P.postState tA tB) - zOpt false (P.postState tA tB) := by linarith
      have hdiv : (2 * bb84SinSq -
          2 * zVal false (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y)) /
            (4 * bb84SinSq) ≤
          (zOpt true (P.postState tA tB) - zOpt false (P.postState tA tB)) / (4 * bb84SinSq) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have heq : 1 - zVal false (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) /
          (2 * bb84SinSq) =
          1 / 2 + (2 * bb84SinSq -
            2 * zVal false (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y)) /
              (4 * bb84SinSq) := by
        field_simp [hs.ne']
        ring
      have href : 1 - (1 / 2 + (zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB)) /
          (4 * bb84SinSq)) =
          1 / 2 + (zOpt true (P.postState tA tB) - zOpt false (P.postState tA tB)) /
            (4 * bb84SinSq) := by ring
      rw [heq, href]
      linarith
    · simp only [↓reduceIte]
      rw [hf] at hopt
      have hnum : 2 * bb84SinSq -
          2 * zVal true (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) ≤
          zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB) := by linarith
      have hdiv : (2 * bb84SinSq -
          2 * zVal true (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y)) /
            (4 * bb84SinSq) ≤
          (zOpt false (P.postState tA tB) - zOpt true (P.postState tA tB)) / (4 * bb84SinSq) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have heq : 1 - zVal true (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) /
          (2 * bb84SinSq) =
          1 / 2 + (2 * bb84SinSq -
            2 * zVal true (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y)) /
              (4 * bb84SinSq) := by
        field_simp [hs.ne']
        ring
      rw [heq]
      linarith
  have hsum_prob := P.toSMPStarProtocol.sum_msgProb x y
  have hz : P.errorProbAt x y + 2 * bb84SinSq * P.lossProbAt x y =
      zVal (f x y) (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y) :=
    (zVal_eq_error_add (f x y) (P.midState x y) (P.alicePOVM x y) (P.bobPOVM x y)).symm
  rw [hz, P.zVal_midState_eq_expectation x y (f x y)]
  calc 1 - (∑ tA, ∑ tB, P.toSMPStarProtocol.msgProb x y tA tB *
          zVal (f x y) (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y)) /
            (2 * bb84SinSq)
      = ∑ tA, ∑ tB, P.toSMPStarProtocol.msgProb x y tA tB *
          (1 - zVal (f x y) (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) /
            (2 * bb84SinSq)) := by
        calc _ = (∑ tA, ∑ tB, P.toSMPStarProtocol.msgProb x y tA tB * 1) -
              ∑ tA, ∑ tB, P.toSMPStarProtocol.msgProb x y tA tB *
                (zVal (f x y) (P.postState tA tB) (P.alicePOVM x y) (P.bobPOVM x y) /
                  (2 * bb84SinSq)) := by
                simp only [mul_one, hsum_prob]
                congr 1
                simp_rw [Finset.sum_div, mul_div_assoc]
          _ = _ := by
                simp_rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun tA _ => Finset.sum_congr rfl fun tB _ => ?_
                ring
    _ ≤ P.toSMPStarProtocol.successProbAt x y := by
        rw [SMPStarProtocol.successProbAt_eq_sum]
        exact Finset.sum_le_sum fun tA _ => Finset.sum_le_sum fun tB _ =>
          mul_le_mul_of_nonneg_left (hpoint tA tB) (P.toSMPStarProtocol.msgProb_nonneg x y tA tB)

/-- Overall winning probability bound (`main.tex:1015`):
`P.toSMPStarProtocol.winProb μ ≥ 1 - (E + 2s L) / (2s)`. -/
theorem toSMPStarProtocol_winProb_ge (P : SlowQuantumFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    1 - (P.errorProb μ + 2 * bb84SinSq * P.lossProb μ) / (2 * bb84SinSq) ≤
      P.toSMPStarProtocol.winProb μ := by
  have hμ : ∑ xy : BitString n × BitString n, (μ xy).toReal = 1 := by
    have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
      simpa only [tsum_fintype] using μ.tsum_coe
    have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
      fun xy _ => μ.apply_ne_top xy
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
  have havg : 1 - (P.errorProb μ + 2 * bb84SinSq * P.lossProb μ) / (2 * bb84SinSq) =
      ∑ xy : BitString n × BitString n, (μ xy).toReal *
        (1 - (P.errorProbAt xy.1 xy.2 + 2 * bb84SinSq * P.lossProbAt xy.1 xy.2) /
          (2 * bb84SinSq)) := by
    rw [P.errorProb_eq_sum μ]
    dsimp only [lossProb]
    calc 1 - ((∑ xy, (μ xy).toReal * P.errorProbAt xy.1 xy.2) +
            2 * bb84SinSq * ∑ xy, (μ xy).toReal * P.lossProbAt xy.1 xy.2) / (2 * bb84SinSq)
        = (∑ xy, (μ xy).toReal * 1) -
            ∑ xy, (μ xy).toReal *
              ((P.errorProbAt xy.1 xy.2 + 2 * bb84SinSq * P.lossProbAt xy.1 xy.2) /
                (2 * bb84SinSq)) := by
          simp only [mul_one, hμ]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun xy _ => ?_
          ring
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun xy _ => ?_
          ring
  rw [havg, SMPStarProtocol.winProb_eq_sum]
  exact Finset.sum_le_sum fun xy _ =>
    mul_le_mul_of_nonneg_left (P.toSMPStarProtocol_successProbAt_ge xy.1 xy.2) ENNReal.toReal_nonneg

/-- Communication cost bound (`main.tex:909–911`) for `toSMPStarProtocol`:
if `1 ≤ q`, `P.qA ≤ q`, and `P.qB ≤ q`, then
`P.toSMPStarProtocol.cost ≤ (log₂ q + 1) * (2 C_G + C_M)`. -/
theorem toSMPStarProtocol_cost_le (P : SlowQuantumFBB84Protocol f) {q : ℕ}
    (hq : 1 ≤ q) (hqA : P.qA ≤ q) (hqB : P.qB ≤ q) :
    P.toSMPStarProtocol.cost ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  have : Nonempty (Transcript P.qA P.gateSet P.schedA) :=
    (P.aliceCircuit (fun _ => false)).nonempty_transcript
  have : Nonempty (Transcript P.qB P.gateSet P.schedB) :=
    (P.bobCircuit (fun _ => false)).nonempty_transcript
  have hA := Transcript.logb_card_le hq hqA P.gateSet P.schedA
  have hB := Transcript.logb_card_le hq hqB P.gateSet P.schedB
  rw [SMPStarProtocol.cost_eq_add_logb]
  dsimp only [toSMPStarProtocol, totalGates, totalMeas]
  calc Real.logb 2 (Fintype.card (Transcript P.qA P.gateSet P.schedA)) +
        Real.logb 2 (Fintype.card (Transcript P.qB P.gateSet P.schedB))
      ≤ (Real.logb 2 q + 1) * (2 * (numGates P.schedA : ℝ) + (numMeas P.schedA : ℝ)) +
        (Real.logb 2 q + 1) * (2 * (numGates P.schedB : ℝ) + (numMeas P.schedB : ℝ)) :=
        add_le_add hA hB
    _ = (Real.logb 2 q + 1) *
          (2 * ((numGates P.schedA + numGates P.schedB : ℕ) : ℝ) +
            ((numMeas P.schedA + numMeas P.schedB : ℕ) : ℝ)) := by
        push_cast; ring

end SlowQuantumFBB84Protocol

/-- **Remark "Slow quantum information"** (`main.tex:1020–1025`): any first-round gate-bounded
protocol acting on an arbitrary fixed tripartite state `ρ_{Q̄AB}` independent of `(x, y)` yields an
`SMP*` protocol with error at most `ε'` whenever `(E + 2s L) / (2s) ≤ ε'`, giving
`SMP*_{μ,ε'}(f) ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem slow_quantum_reduction_to_smpStar {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : SlowQuantumFBB84Protocol f) (μ : PMF (BitString n × BitString n))
    {q : ℕ} (hq : 1 ≤ q) (hqA : P.qA ≤ q) (hqB : P.qB ≤ q)
    {ε' : ℝ}
    (hε' : (P.errorProb μ + 2 * bb84SinSq * P.lossProb μ) / (2 * bb84SinSq) ≤ ε') :
    smpStarComplexity f μ ε' ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  have hcorr : P.toSMPStarProtocol.IsCorrect μ ε' :=
    (P.toSMPStarProtocol.isCorrect_iff μ ε').mpr (by linarith [P.toSMPStarProtocol_winProb_ge μ])
  exact (smpStarComplexity_le_cost P.toSMPStarProtocol hcorr).trans
    (P.toSMPStarProtocol_cost_le hq hqA hqB)

/-! ### Gate-bounded `f`-BB84 protocols (`main.tex:887–899`) -/

/-- A standard `f`-BB84 protocol whose first-round operations are implemented by randomized
adaptive quantum circuits over a size-`4` gate set with single-qubit computational-basis
measurements (`main.tex:887–899`). Alice acts on `qA = ancA + 1` qubits (the incoming BB84
qubit `Q` together with `ancA` ancilla qubits) and Bob acts on `qB` qubits. -/
structure GateBoundedFBB84Protocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Number of ancilla qubits held by Alice initially (total Alice qubits `qA = ancA + 1`). -/
  ancA : ℕ
  /-- Number of qubits held by Bob initially. -/
  qB : ℕ
  /-- System kept by Alice after round 1 (`M_0`). -/
  ιM₀ : Type
  /-- `Fintype` instance for `ιM₀`. -/
  [fintypeM₀ : Fintype ιM₀]
  /-- `DecidableEq` instance for `ιM₀`. -/
  [decEqM₀ : DecidableEq ιM₀]
  [nonemptyM₀ : Nonempty ιM₀]
  /-- System sent by Alice to Bob after round 1 (`M_0'`). -/
  ιM₀' : Type
  /-- `Fintype` instance for `ιM₀'`. -/
  [fintypeM₀' : Fintype ιM₀']
  /-- `DecidableEq` instance for `ιM₀'`. -/
  [decEqM₀' : DecidableEq ιM₀']
  [nonemptyM₀' : Nonempty ιM₀']
  /-- System sent by Bob to Alice after round 1 (`M_1`). -/
  ιM₁ : Type
  /-- `Fintype` instance for `ιM₁`. -/
  [fintypeM₁ : Fintype ιM₁]
  /-- `DecidableEq` instance for `ιM₁`. -/
  [decEqM₁ : DecidableEq ιM₁]
  [nonemptyM₁ : Nonempty ιM₁]
  /-- System kept by Bob after round 1 (`M_1'`). -/
  ιM₁' : Type
  /-- `Fintype` instance for `ιM₁'`. -/
  [fintypeM₁' : Fintype ιM₁']
  /-- `DecidableEq` instance for `ιM₁'`. -/
  [decEqM₁' : DecidableEq ιM₁']
  [nonemptyM₁' : Nonempty ιM₁']
  /-- Routing bijection splitting Alice's `ancA + 1` qubits into `M_0 × M_0'`. -/
  routeA : (Fin (ancA + 1) → Bool) ≃ ιM₀ × ιM₀'
  /-- Routing bijection splitting Bob's `qB` qubits into `M_1 × M_1'`. -/
  routeB : (Fin qB → Bool) ≃ ιM₁ × ιM₁'
  /-- Shared initial bipartite resource state `Ψ_{AB}` on Alice's ancillas and Bob's register. -/
  resourceState : Matrix ((Fin ancA → Bool) × (Fin qB → Bool))
    ((Fin ancA → Bool) × (Fin qB → Bool)) ℂ
  /-- `resourceState` is a density matrix. -/
  isDensityMatrix_resource : IsDensityMatrix resourceState
  /-- Fixed size-`4` gate set of single- and two-qubit unitaries. -/
  gateSet : Fin 4 → GateOp
  /-- Alice's first-round schedule. -/
  schedA : List StepKind
  /-- Bob's first-round schedule. -/
  schedB : List StepKind
  /-- Alice's first-round randomized adaptive circuit on input `x`. -/
  aliceCircuit : BitString n → RandomizedAdaptiveCircuit (ancA + 1) gateSet schedA
  /-- Bob's first-round randomized adaptive circuit on input `y`. -/
  bobCircuit : BitString n → RandomizedAdaptiveCircuit qB gateSet schedB
  /-- Alice's second-round three-outcome POVM on `M = M_0 × M_1`. -/
  alicePOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀ × ιM₁)
  /-- Bob's second-round three-outcome POVM on `M' = M_0' × M_1'`. -/
  bobPOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀' × ιM₁')

namespace GateBoundedFBB84Protocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeM₀ (P : GateBoundedFBB84Protocol f) : Fintype P.ιM₀ := P.fintypeM₀
instance instDecEqM₀ (P : GateBoundedFBB84Protocol f) : DecidableEq P.ιM₀ := P.decEqM₀
instance instNonemptyM₀ (P : GateBoundedFBB84Protocol f) : Nonempty P.ιM₀ := P.nonemptyM₀
instance instFintypeM₀' (P : GateBoundedFBB84Protocol f) : Fintype P.ιM₀' := P.fintypeM₀'
instance instDecEqM₀' (P : GateBoundedFBB84Protocol f) : DecidableEq P.ιM₀' := P.decEqM₀'
instance instNonemptyM₀' (P : GateBoundedFBB84Protocol f) : Nonempty P.ιM₀' := P.nonemptyM₀'
instance instFintypeM₁ (P : GateBoundedFBB84Protocol f) : Fintype P.ιM₁ := P.fintypeM₁
instance instDecEqM₁ (P : GateBoundedFBB84Protocol f) : DecidableEq P.ιM₁ := P.decEqM₁
instance instNonemptyM₁ (P : GateBoundedFBB84Protocol f) : Nonempty P.ιM₁ := P.nonemptyM₁
instance instFintypeM₁' (P : GateBoundedFBB84Protocol f) : Fintype P.ιM₁' := P.fintypeM₁'
instance instDecEqM₁' (P : GateBoundedFBB84Protocol f) : DecidableEq P.ιM₁' := P.decEqM₁'
instance instNonemptyM₁' (P : GateBoundedFBB84Protocol f) : Nonempty P.ιM₁' := P.nonemptyM₁'

/-- Number of qubits acted on by Alice (`ancA + 1`, always at least `1`). -/
def qA (P : GateBoundedFBB84Protocol f) : ℕ := P.ancA + 1

/-- `P.qA = P.ancA + 1`. -/
theorem qA_eq (P : GateBoundedFBB84Protocol f) : P.qA = P.ancA + 1 := by rfl

/-- Total number of first-round gates `C_G` across Alice and Bob. -/
def totalGates (P : GateBoundedFBB84Protocol f) : ℕ :=
  numGates P.schedA + numGates P.schedB

/-- `P.totalGates = numGates P.schedA + numGates P.schedB`. -/
theorem totalGates_eq (P : GateBoundedFBB84Protocol f) :
    P.totalGates = numGates P.schedA + numGates P.schedB := by rfl

/-- Total number of first-round single-qubit measurements `C_M` across Alice and Bob. -/
def totalMeas (P : GateBoundedFBB84Protocol f) : ℕ :=
  numMeas P.schedA + numMeas P.schedB

/-- `P.totalMeas = numMeas P.schedA + numMeas P.schedB`. -/
theorem totalMeas_eq (P : GateBoundedFBB84Protocol f) :
    P.totalMeas = numMeas P.schedA + numMeas P.schedB := by rfl

/-- Input reindexing equivalence `Q × (A × B) ≃ QA × B`. -/
def inputEquiv (P : GateBoundedFBB84Protocol f) :
    (Bool × ((Fin P.ancA → Bool) × (Fin P.qB → Bool))) ≃
      ((Fin (P.ancA + 1) → Bool) × (Fin P.qB → Bool)) :=
  (Equiv.prodAssoc Bool (Fin P.ancA → Bool) (Fin P.qB → Bool)).symm.trans
    ((qubitConsEquiv P.ancA).prodCongr (Equiv.refl (Fin P.qB → Bool)))

/-- Tripartite input reindexing equivalence `Q̄ × (Q × (A × B)) ≃ Q̄ × (QA × B)`. -/
def fullInputEquiv (P : GateBoundedFBB84Protocol f) :
    (Bool × (Bool × ((Fin P.ancA → Bool) × (Fin P.qB → Bool)))) ≃
      (Bool × ((Fin (P.ancA + 1) → Bool) × (Fin P.qB → Bool))) :=
  (Equiv.refl Bool).prodCongr P.inputEquiv

/-- View a `GateBoundedFBB84Protocol` as a general `FBB84Protocol`. -/
@[expose] noncomputable def toFBB84Protocol (P : GateBoundedFBB84Protocol f) :
    FBB84Protocol f where
  ιA := Fin P.ancA → Bool
  ιB := Fin P.qB → Bool
  ιM₀ := P.ιM₀
  ιM₀' := P.ιM₀'
  ιM₁ := P.ιM₁
  ιM₁' := P.ιM₁'
  resourceState := P.resourceState
  isDensityMatrix_resource := P.isDensityMatrix_resource
  κA := (x : BitString n) × ((P.aliceCircuit x).Ω × Transcript (P.ancA + 1) P.gateSet P.schedA)
  κB := (y : BitString n) × ((P.bobCircuit y).Ω × Transcript P.qB P.gateSet P.schedB)
  aliceKraus x k :=
    if h : k.1 = x then
      ((P.aliceCircuit x).krausOp (h ▸ k.2.1, k.2.2)).submatrix P.routeA.symm
        (qubitConsEquiv P.ancA)
    else 0
  aliceKraus_tp x := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single x]
    · have hterm (ωt : (P.aliceCircuit x).Ω × Transcript (P.ancA + 1) P.gateSet P.schedA) :
          (((P.aliceCircuit x).krausOp ωt).submatrix P.routeA.symm (qubitConsEquiv P.ancA))ᴴ *
            (((P.aliceCircuit x).krausOp ωt).submatrix P.routeA.symm (qubitConsEquiv P.ancA)) =
          (((P.aliceCircuit x).krausOp ωt)ᴴ * (P.aliceCircuit x).krausOp ωt).submatrix
            (qubitConsEquiv P.ancA) (qubitConsEquiv P.ancA) := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        exact P.routeA.symm.sum_comp fun r =>
          star ((P.aliceCircuit x).krausOp ωt r (qubitConsEquiv P.ancA p)) *
            (P.aliceCircuit x).krausOp ωt r (qubitConsEquiv P.ancA q)
      simp only [↓reduceDIte, hterm]
      ext p q
      rw [Matrix.sum_apply]
      have htp := congrFun (congrFun (P.aliceCircuit x).krausOp_tp (qubitConsEquiv P.ancA p))
        (qubitConsEquiv P.ancA q)
      rw [Matrix.sum_apply] at htp
      simpa only [Matrix.submatrix_apply, Matrix.one_apply,
        (qubitConsEquiv P.ancA).apply_eq_iff_eq] using htp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun ωt _ => ?_
      simp [hx']
    · simp
  bobKraus y k :=
    if h : k.1 = y then
      ((P.bobCircuit y).krausOp (h ▸ k.2.1, k.2.2)).submatrix P.routeB.symm id
    else 0
  bobKraus_tp y := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single y]
    · have hterm (ωt : (P.bobCircuit y).Ω × Transcript P.qB P.gateSet P.schedB) :
          (((P.bobCircuit y).krausOp ωt).submatrix P.routeB.symm id)ᴴ *
            (((P.bobCircuit y).krausOp ωt).submatrix P.routeB.symm id) =
          ((P.bobCircuit y).krausOp ωt)ᴴ * (P.bobCircuit y).krausOp ωt := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        exact P.routeB.symm.sum_comp fun r =>
          star ((P.bobCircuit y).krausOp ωt r p) * (P.bobCircuit y).krausOp ωt r q
      simp only [↓reduceDIte, hterm]
      exact (P.bobCircuit y).krausOp_tp
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun ωt _ => ?_
      simp [hy']
    · simp
  alicePOVM := P.alicePOVM
  bobPOVM := P.bobPOVM

/-- Alice's Kraus operator in `P.toFBB84Protocol`. -/
theorem toFBB84Protocol_aliceKraus (P : GateBoundedFBB84Protocol f) (x : BitString n)
    (k : P.toFBB84Protocol.κA) :
    P.toFBB84Protocol.aliceKraus x k =
      if h : k.1 = x then
        ((P.aliceCircuit x).krausOp (h ▸ k.2.1, k.2.2)).submatrix P.routeA.symm
          (qubitConsEquiv P.ancA)
      else 0 := rfl

/-- Bob's Kraus operator in `P.toFBB84Protocol`. -/
theorem toFBB84Protocol_bobKraus (P : GateBoundedFBB84Protocol f) (y : BitString n)
    (k : P.toFBB84Protocol.κB) :
    P.toFBB84Protocol.bobKraus y k =
      if h : k.1 = y then
        ((P.bobCircuit y).krausOp (h ▸ k.2.1, k.2.2)).submatrix P.routeB.symm id
      else 0 := rfl

/-- Alice's second-round POVM in `P.toFBB84Protocol`. -/
theorem toFBB84Protocol_alicePOVM (P : GateBoundedFBB84Protocol f) (x y : BitString n) :
    P.toFBB84Protocol.alicePOVM x y = P.alicePOVM x y := rfl

/-- Bob's second-round POVM in `P.toFBB84Protocol`. -/
theorem toFBB84Protocol_bobPOVM (P : GateBoundedFBB84Protocol f) (x y : BitString n) :
    P.toFBB84Protocol.bobPOVM x y = P.bobPOVM x y := rfl

/-- View a `GateBoundedFBB84Protocol` in the purified Bell picture as a `SlowQuantumFBB84Protocol`
with initial state `|Φ⁺⟩⟨Φ⁺|_{Q̄Q} ⊗ Ψ_{AB}` reindexed onto `Q̄ × (QA × B)`. -/
@[expose] noncomputable def toSlowQuantum (P : GateBoundedFBB84Protocol f) :
    SlowQuantumFBB84Protocol f where
  qA := P.ancA + 1
  qB := P.qB
  ιM₀ := P.ιM₀
  ιM₀' := P.ιM₀'
  ιM₁ := P.ιM₁
  ιM₁' := P.ιM₁'
  routeA := P.routeA
  routeB := P.routeB
  initState := Matrix.reindex P.fullInputEquiv P.fullInputEquiv P.toFBB84Protocol.purifiedInitState
  isDensityMatrix_init :=
    isDensityMatrix_reindex P.toFBB84Protocol.purifiedInitState_isDensityMatrix P.fullInputEquiv
  gateSet := P.gateSet
  schedA := P.schedA
  schedB := P.schedB
  aliceCircuit := P.aliceCircuit
  bobCircuit := P.bobCircuit
  alicePOVM := P.alicePOVM
  bobPOVM := P.bobPOVM

/-- The purified mid-protocol state of `P.toFBB84Protocol` equals `P.toSlowQuantum.midState`. -/
theorem toFBB84Protocol_purifiedMidState_eq (P : GateBoundedFBB84Protocol f) (x y : BitString n) :
    P.toFBB84Protocol.purifiedMidState x y = P.toSlowQuantum.midState x y := by
  rw [FBB84Protocol.purifiedMidState_eq_sum]
  dsimp only [SlowQuantumFBB84Protocol.midState]
  rw [Fintype.sum_prod_type]
  change ∑ kA : (x' : BitString n) ×
      ((P.aliceCircuit x').Ω × Transcript (P.ancA + 1) P.gateSet P.schedA),
    ∑ kB : (y' : BitString n) ×
      ((P.bobCircuit y').Ω × Transcript P.qB P.gateSet P.schedB), _ = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun ωtA _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun ωtB _ => ?_
      have hK : (1 : Matrix Bool Bool ℂ) ⊗ₖ
          P.toFBB84Protocol.jointKraus x y (⟨x, ωtA⟩, ⟨y, ωtB⟩) =
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            ((P.aliceCircuit x).krausOp ωtA ⊗ₖ (P.bobCircuit y).krausOp ωtB)).submatrix
              P.toSlowQuantum.fullRouteEquiv.symm P.fullInputEquiv := by
        ext ⟨b₁, ⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨b₂, q, sA, sB⟩
        simp only [Matrix.kroneckerMap_apply, FBB84Protocol.jointKraus_apply]
        dsimp only [toFBB84Protocol, toSlowQuantum, SlowQuantumFBB84Protocol.fullRouteEquiv,
          SlowQuantumFBB84Protocol.routeEquiv, fullInputEquiv, inputEquiv, Matrix.submatrix_apply,
          id_eq]
        simp only [↓reduceDIte]
        rfl
      rw [hK]
      exact submatrix_mul_conjTranspose_eq_reindex P.toSlowQuantum.fullRouteEquiv P.fullInputEquiv
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((P.aliceCircuit x).krausOp ωtA ⊗ₖ (P.bobCircuit y).krausOp ωtB))
        P.toFBB84Protocol.purifiedInitState
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun ωtB _ => ?_
      have hzero : P.toFBB84Protocol.jointKraus x y (⟨x, ωtA⟩, ⟨y', ωtB⟩) = 0 := by
        ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
        rw [FBB84Protocol.jointKraus_apply]
        simp only [toFBB84Protocol, hy', ↓reduceDIte]
        exact mul_zero _
      simp [hzero]
    · simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun ωtA _ => Finset.sum_eq_zero fun kB _ => ?_
    have hzero : P.toFBB84Protocol.jointKraus x y (⟨x', ωtA⟩, kB) = 0 := by
      ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
      rw [FBB84Protocol.jointKraus_apply]
      simp only [toFBB84Protocol, hx', ↓reduceDIte]
      exact zero_mul _
    simp [hzero]
  · simp

/-- Ideal-input correctness of `P.toFBB84Protocol` equals `P.toSlowQuantum.correctProb`. -/
theorem ideal_correctProb_eq_toSlowQuantum (P : GateBoundedFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    P.toFBB84Protocol.correctProb idealBB84Inputs μ = P.toSlowQuantum.correctProb μ := by
  rw [FBB84Protocol.correctProb_eq_sum]
  dsimp only [SlowQuantumFBB84Protocol.correctProb]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [P.toFBB84Protocol.ideal_correctProbAt_eq_purified xy.1 xy.2,
    P.toFBB84Protocol_purifiedMidState_eq xy.1 xy.2]
  rfl

/-- Ideal-input joint loss of `P.toFBB84Protocol` equals `P.toSlowQuantum.lossProb`. -/
theorem ideal_lossProb_eq_toSlowQuantum (P : GateBoundedFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    P.toFBB84Protocol.lossProb idealBB84Inputs μ = P.toSlowQuantum.lossProb μ := by
  rw [FBB84Protocol.lossProb_eq_sum]
  dsimp only [SlowQuantumFBB84Protocol.lossProb]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [P.toFBB84Protocol.ideal_lossProbAt_eq_purified xy.1 xy.2,
    P.toFBB84Protocol_purifiedMidState_eq xy.1 xy.2]
  rfl

/-- Ideal-input error probability of `P.toFBB84Protocol` equals `P.toSlowQuantum.errorProb`. -/
theorem ideal_errorProb_eq_toSlowQuantum (P : GateBoundedFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    P.toFBB84Protocol.errorProb idealBB84Inputs μ = P.toSlowQuantum.errorProb μ := by
  have h1 := P.toFBB84Protocol.errorProb_add_correct_add_loss idealBB84Inputs μ
  rw [P.ideal_correctProb_eq_toSlowQuantum μ, P.ideal_lossProb_eq_toSlowQuantum μ] at h1
  dsimp only [SlowQuantumFBB84Protocol.errorProb]
  linarith

/-- Ideal-input loss-weighted error `E + 2s L` is always nonnegative. -/
theorem ideal_zVal_avg_nonneg (P : GateBoundedFBB84Protocol f)
    (μ : PMF (BitString n × BitString n)) :
    0 ≤ P.toFBB84Protocol.errorProb idealBB84Inputs μ +
      2 * bb84SinSq * P.toFBB84Protocol.lossProb idealBB84Inputs μ := by
  rw [P.toFBB84Protocol.errorProb_eq_sum idealBB84Inputs μ,
    P.toFBB84Protocol.lossProb_eq_sum idealBB84Inputs μ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun xy _ => ?_
  have hterm :
      (μ xy).toReal * P.toFBB84Protocol.errorProbAt idealBB84Inputs xy.1 xy.2 +
        2 * bb84SinSq * ((μ xy).toReal * P.toFBB84Protocol.lossProbAt idealBB84Inputs xy.1 xy.2) =
      (μ xy).toReal *
        (P.toFBB84Protocol.errorProbAt idealBB84Inputs xy.1 xy.2 +
          2 * bb84SinSq * P.toFBB84Protocol.lossProbAt idealBB84Inputs xy.1 xy.2) := by ring
  rw [hterm, P.toFBB84Protocol.ideal_zVal_eq_purified xy.1 xy.2]
  exact mul_nonneg ENNReal.toReal_nonneg
    (zVal_nonneg (f xy.1 xy.2) (P.toFBB84Protocol.purifiedMidState_isDensityMatrix xy.1 xy.2)
      (P.toFBB84Protocol.alicePOVM xy.1 xy.2) (P.toFBB84Protocol.bobPOVM xy.1 xy.2))

end GateBoundedFBB84Protocol

/-! ### Main theorems of Section 4.2 -/

/-- **Theorem `thm:reduction`** (`main.tex:887–899`, sharp repaired `≤` form): any gate-bounded
`f`-BB84 protocol on ideal BB84 inputs with error `E = 1 - C - L`, joint loss `L`, first-round
gates `C_G`, measurements `C_M`, and per-party qubit counts `qA, qB ≤ q` satisfies
`SMP*_{μ,ε'}(f) ≤ (log₂ q + 1)(2 C_G + C_M)` for every `ε' ≥ (E + 2s L) / (2s)`.

(The source paper writes strict `<` at `main.tex:896`, which fails at `E = L = 0`; see
`reduction_strict_ineq_counterexample` in `Witnesses.lean` and `README.md`.) -/
theorem reduction_to_smpStar {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : GateBoundedFBB84Protocol f) (μ : PMF (BitString n × BitString n))
    {q : ℕ} (hqA : P.qA ≤ q) (hqB : P.qB ≤ q)
    {ε' : ℝ}
    (hε' : (P.toFBB84Protocol.errorProb idealBB84Inputs μ +
      2 * bb84SinSq * P.toFBB84Protocol.lossProb idealBB84Inputs μ) / (2 * bb84SinSq) ≤ ε') :
    smpStarComplexity f μ ε' ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  have hq : 1 ≤ q := (Nat.succ_le_succ (Nat.zero_le P.ancA)).trans hqA
  rw [P.ideal_errorProb_eq_toSlowQuantum μ, P.ideal_lossProb_eq_toSlowQuantum μ] at hε'
  exact slow_quantum_reduction_to_smpStar P.toSlowQuantum μ hq hqA hqB hε'

/-- **Theorem `thm:reduction_imperfect`** in `(E, L, η)` form (`main.tex:1029–1062`, sharp `≤`
form): for any `η`-ideal input family `inputs`,
`SMP*_{μ,ε'}(f) ≤ (log₂ q + 1)(2 C_G + C_M)` whenever `(E + 2s L + η) / (2s) ≤ ε'`. -/
theorem reduction_imperfect_to_smpStar_EL {n : ℕ} {f : BitString n → BitString n → Bool}
    {η : ℝ} (P : GateBoundedFBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n))
    {q : ℕ} (hqA : P.qA ≤ q) (hqB : P.qB ≤ q)
    {ε' : ℝ}
    (hε' : (P.toFBB84Protocol.errorProb inputs μ +
      2 * bb84SinSq * P.toFBB84Protocol.lossProb inputs μ + η) / (2 * bb84SinSq) ≤ ε') :
    smpStarComplexity f μ ε' ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  have hcont := (abs_le.mp (imperfect_preparation_continuity P.toFBB84Protocol inputs μ)).1
  have hideal_le : (P.toFBB84Protocol.errorProb idealBB84Inputs μ +
      2 * bb84SinSq * P.toFBB84Protocol.lossProb idealBB84Inputs μ) / (2 * bb84SinSq) ≤ ε' := by
    have hnum : P.toFBB84Protocol.errorProb idealBB84Inputs μ +
        2 * bb84SinSq * P.toFBB84Protocol.lossProb idealBB84Inputs μ ≤
        P.toFBB84Protocol.errorProb inputs μ +
          2 * bb84SinSq * P.toFBB84Protocol.lossProb inputs μ + η := by linarith
    exact (div_le_div_of_nonneg_right hnum two_mul_bb84SinSq_pos.le).trans hε'
  exact reduction_to_smpStar P μ hqA hqB hideal_le

/-- **Theorem `thm:reduction_imperfect`** (`main.tex:1029–1062`, sharp repaired `≤` form):
with `L` the joint-loss probability and `ε` the conditional error probability (`E = ε(1 - L)`),
any `ε' ≥ (1/2) * (ε(1 - L)/s + 2L + η/s)` satisfies
`SMP*_{μ,ε'}(f) ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem reduction_imperfect_to_smpStar {n : ℕ} {f : BitString n → BitString n → Bool}
    {η : ℝ} (P : GateBoundedFBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n))
    {q : ℕ} (hqA : P.qA ≤ q) (hqB : P.qB ≤ q)
    {ε ε' : ℝ}
    (hE : P.toFBB84Protocol.errorProb inputs μ =
      ε * (1 - P.toFBB84Protocol.lossProb inputs μ))
    (hε' : (1 / 2) * (ε * (1 - P.toFBB84Protocol.lossProb inputs μ) / bb84SinSq +
      2 * P.toFBB84Protocol.lossProb inputs μ + η / bb84SinSq) ≤ ε') :
    smpStarComplexity f μ ε' ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  have hs : bb84SinSq ≠ 0 := bb84SinSq_pos.ne'
  have heq : (P.toFBB84Protocol.errorProb inputs μ +
      2 * bb84SinSq * P.toFBB84Protocol.lossProb inputs μ + η) / (2 * bb84SinSq) =
      (1 / 2) * (ε * (1 - P.toFBB84Protocol.lossProb inputs μ) / bb84SinSq +
        2 * P.toFBB84Protocol.lossProb inputs μ + η / bb84SinSq) := by
    rw [hE]
    field_simp [hs]
  exact reduction_imperfect_to_smpStar_EL P inputs μ hqA hqB (heq ▸ hε')

/-- **Corollary `corrolary:IPapplication`** (`main.tex:1066–1082`): for any gate-bounded
`IP_n`-BB84 protocol on uniform `η`-ideal inputs with joint-loss probability `L` and conditional
error `ε` (`E = ε(1 - L)`), whenever `(ε(1 - L)/s + 2L + η/s) < 1`, setting
`ε' = (1/2)(ε(1 - L)/s + 2L + η/s)` gives
`(log₂ q + 1)(2 C_G + C_M) ≥ n + 2 log₂(1 - 2 ε')`. -/
theorem innerProduct_gate_lower_bound {n : ℕ} {η : ℝ}
    (P : GateBoundedFBB84Protocol (innerProduct n)) (inputs : EtaIdealInputs η)
    {q : ℕ} (hqA : P.qA ≤ q) (hqB : P.qB ≤ q)
    {ε : ℝ}
    (hE : P.toFBB84Protocol.errorProb inputs (uniformInputDist n) =
      ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist n)))
    (hsec : ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist n)) / bb84SinSq +
      2 * P.toFBB84Protocol.lossProb inputs (uniformInputDist n) + η / bb84SinSq < 1) :
    let L := P.toFBB84Protocol.lossProb inputs (uniformInputDist n)
    let ε' := (1 / 2) * (ε * (1 - L) / bb84SinSq + 2 * L + η / bb84SinSq)
    (n : ℝ) + 2 * Real.logb 2 (1 - 2 * ε') ≤
      (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  intro L ε'
  have hs : 0 < bb84SinSq := bb84SinSq_pos
  have hε'_nonneg : 0 ≤ ε' := by
    have hcont := (abs_le.mp
      (imperfect_preparation_continuity P.toFBB84Protocol inputs (uniformInputDist n))).1
    have hnn := P.ideal_zVal_avg_nonneg (uniformInputDist n)
    have hsum_nn : 0 ≤ P.toFBB84Protocol.errorProb inputs (uniformInputDist n) +
        2 * bb84SinSq * L + η := by linarith
    have heq : ε' = (P.toFBB84Protocol.errorProb inputs (uniformInputDist n) +
        2 * bb84SinSq * L + η) / (2 * bb84SinSq) := by
      dsimp only [ε', L]
      rw [hE]
      field_simp [hs.ne']
    rw [heq]
    exact div_nonneg hsum_nn two_mul_bb84SinSq_pos.le
  have hε'_lt : ε' < 1 / 2 := by
    dsimp only [ε', L]
    linarith
  exact (smpStarComplexity_innerProduct_lower_bound hε'_nonneg hε'_lt).trans
    (reduction_imperfect_to_smpStar P inputs (uniformInputDist n) hqA hqB hE le_rfl)

end Papers.arxiv_2608_16495
