module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Computability.Probabilistic.Oracle
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_19158.OracleModel

import Cslib.Probability.PMF
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Complexity Classes, Random-Oracle Measure, Kolmogorov 0–1 Law, and Cylinder Density

This module formalizes the complexity classes of `preliminaries.tex:83-107`, basic inclusions,
the random-oracle probability measure `randomOracleMeasure`, Kolmogorov's zero-one law for
finite-modification-invariant measurable events, the finite-cylinder density lemma (used in
Bennett–Gill), and countable machine enumerations under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.quasiBound`, `padQuasi`, `oracleHandler`, `oracleAcceptProb`
* `Papers.arxiv_2608_19158.PromiseBPP`, `PromiseBPPOracle`, `PromiseQuasi`, `PromiseQuasiOracle`,
  `PromiseBQP`, `PromiseBQPOracle`, `PromiseQNC`, `PromiseQNCOracle`, `PromiseHeurBPP`,
  `PromiseHeurBPPOracle`
* `Papers.arxiv_2608_19158.randomOracleMeasure`, `FiniteModInvariant`, `cylinderAtom`
* `Papers.arxiv_2608_19158.OraclePTMCode`: countable canonical enumeration of clocked oracle PTMs.

## Main results

* `Papers.arxiv_2608_19158.PromiseBPP_subset_PromiseBQP`,
  `Papers.arxiv_2608_19158.PromiseBQP_subset_PromiseBQPOracle`,
  `Papers.arxiv_2608_19158.PromiseQNC_subset_PromiseQNCOracle`,
  `Papers.arxiv_2608_19158.PromiseQNCOracle_subset_PromiseBQPOracle`.
* `Papers.arxiv_2608_19158.randomOracle_zero_or_one`: Kolmogorov 0–1 law.
* `Papers.arxiv_2608_19158.exists_cylinder_atom_density`: finite-cylinder density lemma.
* `Papers.arxiv_2608_19158.exists_oraclePTMCode_of_isOraclePPTOn`: canonical countable reduction.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open MeasureTheory ProbabilityTheory Turing Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Complexity Classes (`preliminaries.tex:83-107`) -/

/-- Quasipolynomial padding size `(n + 2) ^ (⌈log₂(n + 2)⌉ ^ c)` (representing `n^{polylog(n)}`). -/
def quasiBound (c n : ℕ) : ℕ :=
  (n + 2) ^ ((Nat.clog 2 (n + 2)) ^ c)

lemma quasiBound_eq (c n : ℕ) : quasiBound c n = (n + 2) ^ ((Nat.clog 2 (n + 2)) ^ c) := by rfl

/-- Pad input `x` with unary budget `quasiBound c x.length` so polynomial time in the padded
encoding length corresponds to `n^{polylog(n)}` time. -/
def padQuasi (c : ℕ) (x : List Bool) : List Bool :=
  encPair encBits encUnary (x, quasiBound c x.length)

lemma padQuasi_eq (c : ℕ) (x : List Bool) :
    padQuasi c x = encPair encBits encUnary (x, quasiBound c x.length) := by rfl

/-- Deterministic stateless oracle handler for `O : List Bool → Bool` answering query `w` with
the one-bit word `[O w]`. -/
noncomputable def oracleHandler (O : Oracle) : Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun q s ↦ PMF.pure ([O q.2], s)

lemma oracleHandler_apply (O : Oracle) (q : Unit × List Bool) (s : Unit) :
    oracleHandler O q s = PMF.pure ([O q.2], s) := by rfl

/-- Acceptance probability of a randomized oracle program `M` on input `x` with oracle `O`. -/
noncomputable def oracleAcceptProb (M : List Bool → WordOracleComp Unit Bool) (O : Oracle)
    (x : List Bool) : ℝ :=
  (((ProbOracleComp.runWith (oracleHandler O) (M x) ()).map Prod.fst) true).toReal

lemma oracleAcceptProb_eq (M : List Bool → WordOracleComp Unit Bool) (O : Oracle) (x : List Bool) :
    oracleAcceptProb M O x =
      (((ProbOracleComp.runWith (oracleHandler O) (M x) ()).map Prod.fst) true).toReal := by rfl

/-- `PromiseBPP` (`preliminaries.tex:89-93`): directly reusing `Cslib.Complexity.PromiseBPP`. -/
abbrev PromiseBPP : Set (PromiseProblem (List Bool)) :=
  Cslib.Complexity.PromiseBPP encBits

/-- `PromiseBPP^O`: promise problems solved with bounded error `(2/3, 1/3)` by a strict
polynomial-time randomized oracle Turing machine (`IsOraclePPTOn`) with access to `O`. -/
def PromiseBPPOracle (O : Oracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ M : List Bool → WordOracleComp Unit Bool,
    IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
    (∀ x ∈ L.yes, 2 / 3 ≤ oracleAcceptProb M O x) ∧
    (∀ x ∈ L.no, oracleAcceptProb M O x ≤ 1 / 3)}

/-- `PromiseQuasi` (`preliminaries.tex:95`): promise problems solved with bounded error
`(2/3, 1/3)` in randomized quasipolynomial time `n^{polylog(n)}`. -/
def PromiseQuasi : Set (PromiseProblem (List Bool)) :=
  {L | ∃ (c : ℕ) (M : List Bool → ProbComp Bool),
    IsPPTOn encBits encBool M ∧
    (∀ x ∈ L.yes, 2 / 3 ≤ Pr[M (padQuasi c x)]) ∧
    (∀ x ∈ L.no, Pr[M (padQuasi c x)] ≤ 1 / 3)}

/-- `PromiseQuasi^O`: promise problems solved with bounded error `(2/3, 1/3)` in randomized
quasipolynomial time `n^{polylog(n)}` with access to oracle `O`. -/
def PromiseQuasiOracle (O : Oracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
    IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
    (∀ x ∈ L.yes, 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
    (∀ x ∈ L.no, oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3)}

/-- `PromiseBQP` (`preliminaries.tex:94`): promise problems solved with bounded error `(2/3, 1/3)`
by a polynomial-time uniform family of quantum circuits (`Cslib.Quantum.UniformCircuitFamily`). -/
def PromiseBQP : Set (PromiseProblem (List Bool)) :=
  {L | ∃ F : UniformCircuitFamily,
    (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb x) ∧
    (∀ x ∈ L.no, F.acceptProb x ≤ 1 / 3)}

/-- Polynomial-time uniform family of layered quantum oracle circuits. -/
structure UniformOracleCircuitFamily where
  /-- Well-formed layered oracle circuit for inputs of length `n`. -/
  circuit : ℕ → LayeredOracleCircuit
  /-- Uniform polynomial-time circuit generator from unary input length `n`. -/
  computableInPolyTime_circuit : ComputableInPolyTime circuit encUnary encLayeredOracleCircuit
  /-- Well-formedness on every input length `n`. -/
  wellFormed : ∀ n, (circuit n).WellFormed n

/-- Acceptance probability of a uniform quantum oracle circuit family on input `x` and oracle
`O`. -/
noncomputable def UniformOracleCircuitFamily.acceptProb (F : UniformOracleCircuitFamily)
    (O : Oracle) (x : List Bool) : ℝ :=
  (F.circuit x.length).acceptProb O x

lemma UniformOracleCircuitFamily.acceptProb_eq (F : UniformOracleCircuitFamily)
    (O : Oracle) (x : List Bool) :
    F.acceptProb O x = (F.circuit x.length).acceptProb O x := by rfl

/-- `PromiseBQP^O`: promise problems solved with bounded error `(2/3, 1/3)` by a polynomial-time
uniform family of quantum oracle circuits with access to `O`. -/
def PromiseBQPOracle (O : Oracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ F : UniformOracleCircuitFamily,
    (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb O x) ∧
    (∀ x ∈ L.no, F.acceptProb O x ≤ 1 / 3)}

/-- Polynomial-time uniform family of polylogarithmic-depth quantum circuits (`QNC`). -/
structure UniformQNCFamily where
  /-- Layered circuit for inputs of length `n`. -/
  circuit : ℕ → LayeredCircuit
  /-- Uniform polynomial-time generator from unary input length `n`. -/
  computableInPolyTime_circuit : ComputableInPolyTime circuit encUnary encLayeredCircuit
  /-- Well-formedness on every input length `n`. -/
  wellFormed : ∀ n, (circuit n).WellFormed n
  /-- Polylogarithmic depth bound `depth (circuit n) ≤ c₁ * (⌈log₂(n + 2)⌉) ^ c₂`. -/
  polylog_depth : ∃ c₁ c₂ : ℕ, ∀ n, (circuit n).depth ≤ c₁ * (Nat.clog 2 (n + 2)) ^ c₂

/-- Acceptance probability of a `UniformQNCFamily` on input `x`. -/
noncomputable def UniformQNCFamily.acceptProb (F : UniformQNCFamily) (x : List Bool) : ℝ :=
  (F.circuit x.length).acceptProb x

lemma UniformQNCFamily.acceptProb_eq (F : UniformQNCFamily) (x : List Bool) :
    F.acceptProb x = (F.circuit x.length).acceptProb x := by rfl

/-- `PromiseQNC` (`preliminaries.tex:96-100`): promise problems solved with bounded error
`(2/3, 1/3)` by a polynomial-time uniform polylog-depth family of quantum circuits. -/
def PromiseQNC : Set (PromiseProblem (List Bool)) :=
  {L | ∃ F : UniformQNCFamily,
    (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb x) ∧
    (∀ x ∈ L.no, F.acceptProb x ≤ 1 / 3)}

/-- Polynomial-time uniform family of polylogarithmic-depth quantum oracle circuits (`QNC^O`). -/
structure UniformQNCOracleFamily extends UniformOracleCircuitFamily where
  /-- Polylogarithmic depth bound `depth (circuit n) ≤ c₁ * (⌈log₂(n + 2)⌉) ^ c₂`. -/
  polylog_depth : ∃ c₁ c₂ : ℕ, ∀ n, (circuit n).depth ≤ c₁ * (Nat.clog 2 (n + 2)) ^ c₂

/-- `PromiseQNC^O`: promise problems solved with bounded error `(2/3, 1/3)` by a polynomial-time
uniform polylog-depth family of quantum oracle circuits with access to `O`. -/
def PromiseQNCOracle (O : Oracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ F : UniformQNCOracleFamily,
    (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb O x) ∧
    (∀ x ∈ L.no, F.acceptProb O x ≤ 1 / 3)}

/-- Whether an acceptance probability `p` is incorrect on instance `x` for promise problem `L`
(`preliminaries.tex:105`): `x ∈ L.yes ∧ p < 2/3` or `x ∈ L.no ∧ p > 1/3`. -/
def IsIncorrectAt (L : PromiseProblem (List Bool)) (x : List Bool) (p : ℝ) : Prop :=
  (x ∈ L.yes ∧ p < 2 / 3) ∨ (x ∈ L.no ∧ 1 / 3 < p)

/-- Fraction of `n`-bit strings `x : Fin n → Bool` on which probability function `prob` is
incorrect for promise problem `L`. -/
noncomputable def incorrectFraction (L : PromiseProblem (List Bool)) (prob : List Bool → ℝ)
    (n : ℕ) : ℝ :=
  unifProbPred (fun x : Fin n → Bool ↦ IsIncorrectAt L (List.ofFn x) (prob (List.ofFn x)))

/-- `PromiseHeurBPP` (`preliminaries.tex:101-106`): for every `c : ℕ`, a strict PPT machine is
incorrect on at most a `1 / n ^ c` fraction of `n`-bit inputs (for all `n ≥ 1`). -/
def PromiseHeurBPP : Set (PromiseProblem (List Bool)) :=
  {L | ∀ c : ℕ, ∃ M : List Bool → ProbComp Bool,
    IsPPTOn encBits encBool M ∧
    ∀ n : ℕ, 1 ≤ n → incorrectFraction L (fun x ↦ Pr[M x]) n ≤ 1 / (n : ℝ) ^ c}

/-- `PromiseHeurBPP^O`: relativized `PromiseHeurBPP` with oracle `O`. -/
def PromiseHeurBPPOracle (O : Oracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∀ c : ℕ, ∃ M : List Bool → WordOracleComp Unit Bool,
    IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
    ∀ n : ℕ, 1 ≤ n → incorrectFraction L (fun x ↦ oracleAcceptProb M O x) n ≤ 1 / (n : ℝ) ^ c}

lemma mem_PromiseBPPOracle_iff {O : Oracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseBPPOracle O ↔
      ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        (∀ x ∈ L.yes, 2 / 3 ≤ oracleAcceptProb M O x) ∧
        (∀ x ∈ L.no, oracleAcceptProb M O x ≤ 1 / 3) := by
  rfl

lemma mem_PromiseQuasi_iff {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQuasi ↔
      ∃ (c : ℕ) (M : List Bool → ProbComp Bool),
        IsPPTOn encBits encBool M ∧
        (∀ x ∈ L.yes, 2 / 3 ≤ Pr[M (padQuasi c x)]) ∧
        (∀ x ∈ L.no, Pr[M (padQuasi c x)] ≤ 1 / 3) := by
  rfl

lemma mem_PromiseQuasiOracle_iff {O : Oracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQuasiOracle O ↔
      ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        (∀ x ∈ L.yes, 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
        (∀ x ∈ L.no, oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3) := by
  rfl

lemma mem_PromiseBQP_iff {L : PromiseProblem (List Bool)} :
    L ∈ PromiseBQP ↔
      ∃ F : UniformCircuitFamily,
        (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb x) ∧
        (∀ x ∈ L.no, F.acceptProb x ≤ 1 / 3) := by
  rfl

lemma mem_PromiseBQPOracle_iff {O : Oracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseBQPOracle O ↔
      ∃ F : UniformOracleCircuitFamily,
        (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb O x) ∧
        (∀ x ∈ L.no, F.acceptProb O x ≤ 1 / 3) := by
  rfl

lemma mem_PromiseQNC_iff {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQNC ↔
      ∃ F : UniformQNCFamily,
        (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb x) ∧
        (∀ x ∈ L.no, F.acceptProb x ≤ 1 / 3) := by
  rfl

lemma mem_PromiseQNCOracle_iff {O : Oracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQNCOracle O ↔
      ∃ F : UniformQNCOracleFamily,
        (∀ x ∈ L.yes, 2 / 3 ≤ F.acceptProb O x) ∧
        (∀ x ∈ L.no, F.acceptProb O x ≤ 1 / 3) := by
  rfl

lemma mem_PromiseHeurBPP_iff {L : PromiseProblem (List Bool)} :
    L ∈ PromiseHeurBPP ↔
      ∀ c : ℕ, ∃ M : List Bool → ProbComp Bool,
        IsPPTOn encBits encBool M ∧
        ∀ n : ℕ, 1 ≤ n → incorrectFraction L (fun x ↦ Pr[M x]) n ≤ 1 / (n : ℝ) ^ c := by
  rfl

lemma mem_PromiseHeurBPPOracle_iff {O : Oracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseHeurBPPOracle O ↔
      ∀ c : ℕ, ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ n : ℕ, 1 ≤ n →
          incorrectFraction L (fun x ↦ oracleAcceptProb M O x) n ≤ 1 / (n : ℝ) ^ c := by
  rfl

lemma isIncorrectAt_iff {L : PromiseProblem (List Bool)} {x : List Bool} {p : ℝ} :
    IsIncorrectAt L x p ↔ (x ∈ L.yes ∧ p < 2 / 3) ∨ (x ∈ L.no ∧ 1 / 3 < p) := by
  rfl

lemma incorrectFraction_eq {L : PromiseProblem (List Bool)} {prob : List Bool → ℝ} {n : ℕ} :
    incorrectFraction L prob n =
      unifProbPred (fun x : Fin n → Bool ↦ IsIncorrectAt L (List.ofFn x) (prob (List.ofFn x))) := by
  rfl

/-! ### Part 2: Basic Complexity-Class Inclusions -/

/-- `PromiseBPP ⊆ PromiseBQP`: identical to `Cslib.Complexity.BPP_subset_BQP` on promise
problems. -/
theorem PromiseBPP_subset_PromiseBQP : PromiseBPP ⊆ PromiseBQP := by
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨F, hF⟩ := Cslib.Complexity.exists_uniformCircuitFamily hV
  refine ⟨(UniformVerifierFamily.ofMA F 0 p).toUniformCircuitFamily, ?_, ?_⟩
  · intro x hx
    rw [UniformVerifierFamily.acceptProb_ofMA_zeroWitness F p x (fun w ↦ V (x, w))
      (fun w _ ↦ hF (x, w))]
    have h := (hL x).1 hx
    rw [le_div_iff₀ (by positivity)]
    linarith [show (2 * 2 ^ p.eval x.length : ℝ) ≤
      3 * ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool ↦
        V (x, List.ofFn r) = true).card : ℝ) from mod_cast h]
  · intro x hx
    rw [UniformVerifierFamily.acceptProb_ofMA_zeroWitness F p x (fun w ↦ V (x, w))
      (fun w _ ↦ hF (x, w))]
    have h := (hL x).2 hx
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (p.eval x.length) → Bool)))
      fun r ↦ V (x, List.ofFn r) = true
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] at hsum
    rw [div_le_iff₀ (by positivity)]
    linarith [show (2 * 2 ^ p.eval x.length : ℝ) ≤
      3 * ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool ↦
        V (x, List.ofFn r) = false).card : ℝ) from mod_cast h,
      show (((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool ↦
        V (x, List.ofFn r) = true).card : ℝ) +
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool ↦
          V (x, List.ofFn r) = false).card : ℝ)) = 2 ^ p.eval x.length from mod_cast hsum]

/-- Every problem in `PromiseBQP` belongs to `PromiseBQP^O` for every oracle `O` (zero queries). -/
theorem PromiseBQP_subset_PromiseBQPOracle (O : Oracle) :
    PromiseBQP ⊆ PromiseBQPOracle O := by
  rintro L ⟨F, hyes, hno⟩
  let G : UniformOracleCircuitFamily :=
    { circuit := fun n ↦ LayeredOracleCircuit.ofGateCodes (F.width n) (F.gates n)
      computableInPolyTime_circuit :=
        LayeredOracleCircuit.computableInPolyTime_ofGateCodes F.computableInPolyTime_width
          F.computableInPolyTime_gates
      wellFormed := fun n ↦
        LayeredOracleCircuit.wellFormed_ofGateCodes (F.le_width n) (F.width_pos n)
          (F.wellFormed n) }
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    rw [UniformOracleCircuitFamily.acceptProb]
    change (LayeredOracleCircuit.ofGateCodes (F.width x.length) (F.gates x.length)).acceptProb O x
      ≥ 2 / 3
    rw [LayeredOracleCircuit.acceptProb_ofGateCodes]
    exact hyes x hx
  · intro x hx
    rw [UniformOracleCircuitFamily.acceptProb]
    change (LayeredOracleCircuit.ofGateCodes (F.width x.length) (F.gates x.length)).acceptProb O x
      ≤ 1 / 3
    rw [LayeredOracleCircuit.acceptProb_ofGateCodes]
    exact hno x hx

/-- Every problem in `PromiseQNC` belongs to `PromiseQNC^O` for every oracle `O` (zero queries). -/
theorem PromiseQNC_subset_PromiseQNCOracle (O : Oracle) :
    PromiseQNC ⊆ PromiseQNCOracle O := by
  rintro L ⟨F, hyes, hno⟩
  let G : UniformQNCOracleFamily :=
    { circuit := fun n ↦ LayeredOracleCircuit.ofLayeredCircuit (F.circuit n)
      computableInPolyTime_circuit :=
        LayeredOracleCircuit.computableInPolyTime_ofLayeredCircuit F.computableInPolyTime_circuit
      wellFormed := fun n ↦ LayeredOracleCircuit.wellFormed_ofLayeredCircuit (F.wellFormed n)
      polylog_depth := by
        obtain ⟨c₁, c₂, hdep⟩ := F.polylog_depth
        exact ⟨c₁, c₂, fun n ↦ by
          rw [LayeredOracleCircuit.depth_ofLayeredCircuit]
          exact hdep n⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    rw [UniformOracleCircuitFamily.acceptProb]
    change (LayeredOracleCircuit.ofLayeredCircuit (F.circuit x.length)).acceptProb O x ≥ 2 / 3
    rw [LayeredOracleCircuit.acceptProb_ofLayeredCircuit]
    exact hyes x hx
  · intro x hx
    rw [UniformOracleCircuitFamily.acceptProb]
    change (LayeredOracleCircuit.ofLayeredCircuit (F.circuit x.length)).acceptProb O x ≤ 1 / 3
    rw [LayeredOracleCircuit.acceptProb_ofLayeredCircuit]
    exact hno x hx

/-- Every problem in `PromiseQNC^O` belongs to `PromiseBQP^O`. -/
theorem PromiseQNCOracle_subset_PromiseBQPOracle (O : Oracle) :
    PromiseQNCOracle O ⊆ PromiseBQPOracle O := by
  rintro L ⟨F, hyes, hno⟩
  exact ⟨F.toUniformOracleCircuitFamily, hyes, hno⟩

/-! ### Part 3: Random Oracle Measure, Kolmogorov 0–1 Law, and Cylinder Density -/

/-- Uniform single-bit Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def fairBitMeasure : Measure Bool :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fairBitMeasure := by
  unfold fairBitMeasure
  infer_instance

/-- Random oracle probability measure: independent uniform random bit for every finite binary
string `w : List Bool`. -/
noncomputable def randomOracleMeasure : Measure Oracle :=
  Measure.infinitePi fun _ : List Bool ↦ fairBitMeasure

instance : IsProbabilityMeasure randomOracleMeasure := by
  unfold randomOracleMeasure
  infer_instance

/-- A measurable event `A : Set Oracle` is invariant under finite oracle modifications if flipping
any single bit `w` preserves membership in `A`. -/
def FiniteModInvariant (A : Set Oracle) : Prop :=
  ∀ (O : Oracle) (w : List Bool) (b : Bool), O ∈ A ↔ Function.update O w b ∈ A

lemma finiteModInvariant_iff {A : Set Oracle} :
    FiniteModInvariant A ↔
      ∀ (O : Oracle) (w : List Bool) (b : Bool), O ∈ A ↔ Function.update O w b ∈ A := by rfl

lemma finiteModInvariant_updateFinset {A : Set Oracle} (hinv : FiniteModInvariant A)
    (S : Finset (List Bool)) (O : Oracle) (v : S → Bool) :
    O ∈ A ↔ Function.updateFinset O S v ∈ A := by
  classical
  induction S using Finset.induction_on generalizing O with
  | empty => simp
  | insert w S hw ih =>
    have h1 : Function.updateFinset O (insert w S) v =
        Function.update (Function.updateFinset O S (fun u ↦ v ⟨u.1, Finset.mem_insert_of_mem u.2⟩))
          w (v ⟨w, Finset.mem_insert_self w S⟩) := by
      ext u
      by_cases hu : u = w
      · subst hu; simp [Function.updateFinset]
      · by_cases huS : u ∈ S
        · simp [Function.updateFinset, hu, huS]
        · simp [Function.updateFinset, hu, huS]
    rw [h1, ← hinv _ w (v ⟨w, Finset.mem_insert_self w S⟩)]
    exact ih O (fun u ↦ v ⟨u.1, Finset.mem_insert_of_mem u.2⟩)

/-- A cylinder atom `{O | ∀ w ∈ S, O w = v w}` fixing finitely many oracle bits. -/
def cylinderAtom (S : Finset (List Bool)) (v : S → Bool) : Set Oracle :=
  {O | S.restrict O = v}

lemma mem_cylinderAtom_iff {S : Finset (List Bool)} {v : S → Bool} {O : Oracle} :
    O ∈ cylinderAtom S v ↔ S.restrict O = v := by rfl

lemma measurableSet_cylinderAtom (S : Finset (List Bool)) (v : S → Bool) :
    MeasurableSet (cylinderAtom S v) := by
  change MeasurableSet (S.restrict (π := fun _ : List Bool ↦ Bool) ⁻¹' ({v} : Set (∀ _ : S, Bool)))
  exact (measurable_restrict S) MeasurableSet.of_discrete

lemma randomOracleMeasure_cylinderAtom (S : Finset (List Bool)) (v : S → Bool) :
    randomOracleMeasure (cylinderAtom S v) = ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
  classical
  have heq : cylinderAtom S v = cylinder S ({v} : Set (∀ _ : S, Bool)) := by
    ext O; simp [cylinderAtom, cylinder]
  rw [heq, randomOracleMeasure]
  rw [Measure.infinitePi_cylinder (μ := fun _ : List Bool ↦ fairBitMeasure)
    (s := S) (S := ({v} : Set (∀ _ : S, Bool))) MeasurableSet.of_discrete]
  have hpi : ({v} : Set (∀ i : S, Bool)) = Set.univ.pi fun i : S ↦ ({v i} : Set Bool) := by
    ext u; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  have hfac : ∀ i : S, fairBitMeasure ({v i} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    unfold fairBitMeasure
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      Cslib.Probability.PMF.uniformOfFintype_apply]
    simp
  simp [hfac]

lemma randomOracleMeasure_cylinderAtom_pos (S : Finset (List Bool)) (v : S → Bool) :
    0 < randomOracleMeasure (cylinderAtom S v) := by
  rw [randomOracleMeasure_cylinderAtom]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) S.card

private lemma fairBitMeasure_map_not : fairBitMeasure.map Bool.not = fairBitMeasure := by
  ext s _
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  unfold fairBitMeasure
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype, Fintype.sum_bool, Fintype.sum_bool,
    add_comm]
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
    simp [Set.indicator, Set.mem_preimage, h1, h2, Cslib.Probability.PMF.uniformOfFintype_apply]

lemma randomOracleMeasure_inter_cylinderAtom_of_invariant {A : Set Oracle}
    (hA : MeasurableSet A) (hinv : FiniteModInvariant A) (S : Finset (List Bool)) (v : S → Bool) :
    randomOracleMeasure (A ∩ cylinderAtom S v) =
      randomOracleMeasure A * randomOracleMeasure (cylinderAtom S v) := by
  classical
  have hsame : ∀ u : S → Bool,
      randomOracleMeasure (A ∩ cylinderAtom S u) = randomOracleMeasure (A ∩ cylinderAtom S v) := by
    intro u
    let f : List Bool → Bool → Bool := fun w b ↦
      if h : w ∈ S then (if u ⟨w, h⟩ = v ⟨w, h⟩ then b else !b) else b
    let flipS : Oracle → Oracle := fun O w ↦ f w (O w)
    have hmp : MeasurePreserving flipS randomOracleMeasure randomOracleMeasure := by
      have hmeas : Measurable flipS := by
        rw [measurable_pi_iff]
        intro w
        exact (measurable_of_finite (f w)).comp (measurable_pi_apply w)
      refine ⟨hmeas, ?_⟩
      rw [randomOracleMeasure]
      change (Measure.infinitePi fun _ : List Bool ↦ fairBitMeasure).map
          (fun O w ↦ f w (O w)) = _
      rw [Measure.infinitePi_map_pi (μ := fun _ : List Bool ↦ fairBitMeasure)
        (fun w ↦ measurable_of_finite (f w))]
      congr 1; funext w
      by_cases hw : w ∈ S
      · by_cases huv : u ⟨w, hw⟩ = v ⟨w, hw⟩
        · have hf : f w = id := by ext b; simp [f, hw, huv]
          rw [hf, Measure.map_id]
        · have hf : f w = Bool.not := by ext b; simp [f, hw, huv]
          rw [hf]
          exact fairBitMeasure_map_not
      · have hf : f w = id := by ext b; simp [f, hw]
        rw [hf, Measure.map_id]
    have hpre : flipS ⁻¹' (A ∩ cylinderAtom S u) = A ∩ cylinderAtom S v := by
      ext O
      simp only [Set.mem_preimage, Set.mem_inter_iff, cylinderAtom, Set.mem_ofPred_eq]
      have hup : flipS O = Function.updateFinset O S
          (fun w ↦ if u w = v w then O w.1 else !O w.1) := by
        ext w
        by_cases hw : w ∈ S <;> simp [flipS, f, Function.updateFinset, hw]
      have hAiff : flipS O ∈ A ↔ O ∈ A := by
        rw [hup]; exact (finiteModInvariant_updateFinset hinv S O _).symm
      have hCiff : S.restrict (flipS O) = u ↔ S.restrict O = v := by
        simp only [funext_iff]
        refine forall_congr' fun w ↦ ?_
        change f w.1 (O w.1) = u w ↔ O w.1 = v w
        simp only [f, w.2, ↓reduceDIte]
        cases hu : u w <;> cases hv : v w <;> cases hO : O w.1 <;> simp
      exact and_congr hAiff hCiff
    rw [← hmp.measure_preimage (hA.inter (measurableSet_cylinderAtom S u)).nullMeasurableSet, hpre]
  have hpart : A = ⋃ u : S → Bool, A ∩ cylinderAtom S u := by
    ext O
    simp only [Set.mem_iUnion, Set.mem_inter_iff, cylinderAtom, Set.mem_ofPred_eq]
    exact ⟨fun hO ↦ ⟨S.restrict O, hO, rfl⟩, fun ⟨_, hO, _⟩ ↦ hO⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun u : S → Bool ↦ A ∩ cylinderAtom S u) := by
    intro u₁ u₂ hne
    change Disjoint (A ∩ cylinderAtom S u₁) (A ∩ cylinderAtom S u₂)
    rw [Set.disjoint_left]
    intro O h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsum :
      randomOracleMeasure A = ∑ u : S → Bool, randomOracleMeasure (A ∩ cylinderAtom S u) := by
    conv_lhs => rw [hpart]
    rw [measure_iUnion hdisj (fun u ↦ hA.inter (measurableSet_cylinderAtom S u)), tsum_fintype]
  simp_rw [hsame] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul] at hsum
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hsum
  rw [randomOracleMeasure_cylinderAtom, hsum, mul_comm, ← mul_assoc,
    show ((2 : ℝ≥0∞)⁻¹) ^ S.card * (2 ^ S.card : ℕ) = 1 by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by simp),
        one_pow],
    one_mul]

/-- **Kolmogorov's zero-one law** for measurable events on `randomOracleMeasure` that are
invariant under changing finitely many oracle bits. -/
theorem randomOracle_zero_or_one {A : Set Oracle} (hA : MeasurableSet A)
    (hinv : FiniteModInvariant A) :
    randomOracleMeasure A = 0 ∨ randomOracleMeasure A = 1 := by
  classical
  have hindep_cyl : ∀ B ∈ measurableCylinders (fun _ : List Bool ↦ Bool),
      randomOracleMeasure (A ∩ B) = randomOracleMeasure A * randomOracleMeasure B := by
    intro B hB
    obtain ⟨S, U, _, rfl⟩ := (mem_measurableCylinders B).mp hB
    have hBU : cylinder S U = ⋃ v ∈ U.toFinset, cylinderAtom S v := by
      ext O; simp [cylinder, cylinderAtom]
    have hdisj : Set.PairwiseDisjoint (U.toFinset : Set (S → Bool)) (cylinderAtom S) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (cylinderAtom S u₁) (cylinderAtom S u₂)
      rw [Set.disjoint_left]
      intro O h1 h2
      exact hne (h1.symm.trans h2)
    have hdisjA : Set.PairwiseDisjoint (U.toFinset : Set (S → Bool))
        (fun v ↦ A ∩ cylinderAtom S v) := fun u₁ h1 u₂ h2 hne ↦
      (hdisj h1 h2 hne).mono Set.inter_subset_right Set.inter_subset_right
    have hAB : A ∩ cylinder S U = ⋃ v ∈ U.toFinset, A ∩ cylinderAtom S v := by
      rw [hBU, Set.inter_iUnion₂]
    rw [hAB, hBU,
      measure_biUnion_finset hdisjA (fun v _ ↦ hA.inter (measurableSet_cylinderAtom S v)),
      measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cylinderAtom S v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦
      randomOracleMeasure_inter_cylinderAtom_of_invariant hA hinv S v
  have hindep_all : ∀ B : Set Oracle, MeasurableSet B →
      randomOracleMeasure (A ∩ B) = randomOracleMeasure A * randomOracleMeasure B := by
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter
      (s := measurableCylinders (fun _ : List Bool ↦ Bool))
      (generateFrom_measurableCylinders (α := fun _ : List Bool ↦ Bool)).symm
      isPiSystem_measurableCylinders with
    | empty => simp
    | basic C hC => exact hindep_cyl C hC
    | compl B hBm ih =>
      have htot : randomOracleMeasure (A ∩ B) + randomOracleMeasure (A ∩ Bᶜ) =
          randomOracleMeasure A := by
        have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        rw [← measure_union hd (hA.inter hBm.compl), ← Set.inter_union_distrib_left,
          Set.union_compl_self, Set.inter_univ]
      have hBtot : randomOracleMeasure B + randomOracleMeasure Bᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hBm.compl, Set.union_compl_self, measure_univ]
      have hmul : randomOracleMeasure A * randomOracleMeasure B +
          randomOracleMeasure A * randomOracleMeasure Bᶜ = randomOracleMeasure A := by
        rw [← mul_add, hBtot, mul_one]
      rw [ih] at htot
      exact (ENNReal.add_right_inj
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
        (htot.trans hmul.symm)
    | iUnion f hdisj hf ih =>
      rw [Set.inter_iUnion,
        measure_iUnion
          (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)
          (fun i ↦ hA.inter (hf i)),
        measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
      exact tsum_congr ih
  have hsq : randomOracleMeasure A = randomOracleMeasure A * randomOracleMeasure A := by
    have := hindep_all A hA
    simpa [Set.inter_self] using this
  have hle : randomOracleMeasure A ≠ ⊤ := measure_ne_top _ _
  by_cases h0 : randomOracleMeasure A = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hmul : randomOracleMeasure A * 1 = randomOracleMeasure A * randomOracleMeasure A := by
      simpa using hsq
    exact ((ENNReal.mul_right_inj h0 hle).mp hmul).symm

/-- Measurable cylinder algebra approximation: any measurable event on `randomOracleMeasure` can
be approximated arbitrarily closely in symmetric difference by a measurable cylinder. -/
theorem exists_measurableCylinder_symmDiff_lt {B : Set Oracle} (hB : MeasurableSet B)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C ∈ measurableCylinders (fun _ : List Bool ↦ Bool),
      randomOracleMeasure (symmDiff B C) < η := by
  classical
  let 𝒢 : Set (Set Oracle) :=
    {E | MeasurableSet E ∧ ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ C ∈ measurableCylinders (fun _ : List Bool ↦ Bool),
        randomOracleMeasure (symmDiff E C) < δ}
  have h𝒢_empty : (∅ : Set Oracle) ∈ 𝒢 :=
    ⟨MeasurableSet.empty, fun δ hδ ↦ ⟨∅, empty_mem_measurableCylinders _, by simpa using hδ⟩⟩
  have h𝒢_compl : ∀ E, E ∈ 𝒢 → Eᶜ ∈ 𝒢 := fun E ⟨hEm, hEa⟩ ↦
    ⟨hEm.compl, fun δ hδ ↦ by
      obtain ⟨C, hC, hlt⟩ := hEa δ hδ
      have hsc : symmDiff Eᶜ Cᶜ = symmDiff E C := by
        ext x; by_cases hx1 : x ∈ E <;> by_cases hx2 : x ∈ C <;> simp [symmDiff, hx1, hx2]
      exact ⟨Cᶜ, compl_mem_measurableCylinders hC, by rwa [hsc]⟩⟩
  have h𝒢_iUnion : ∀ f : ℕ → Set Oracle, (∀ n, f n ∈ 𝒢) → (⋃ n, f n) ∈ 𝒢 := fun f hf ↦ by
    have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ (hf n).1
    refine ⟨MeasurableSet.iUnion hfm, fun δ hδ ↦ ?_⟩
    by_cases hδtop : δ = ⊤
    · subst hδtop
      exact ⟨∅, empty_mem_measurableCylinders _,
        lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)⟩
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
    let u : ℕ → Set Oracle := fun N ↦ ⋃ n < N, f n
    have hu_meas : ∀ N, MeasurableSet (u N) := fun N ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hfm n
    have hu_mono : Monotone u := fun a b hab x hx ↦ by
      simp only [u, Set.mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨n, hn, hxn⟩ := hx
      exact ⟨n, lt_of_lt_of_le hn hab, hxn⟩
    have hu_union : ⋃ N, u N = ⋃ n, f n := by
      ext x; simp only [u, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
    have hsup : ⨆ N, randomOracleMeasure (u N) = randomOracleMeasure (⋃ n, f n) := by
      rw [← hu_union, hu_mono.measure_iUnion]
    have hexN : ∃ N : ℕ, randomOracleMeasure ((⋃ n, f n) \ u N) < δ / 2 := by
      by_contra hall
      push Not at hall
      have hle_sup : ⨆ N, (randomOracleMeasure (u N) + δ / 2) ≤
          randomOracleMeasure (⋃ n, f n) := by
        refine iSup_le fun N ↦ ?_
        have hsub : u N ⊆ ⋃ n, f n := fun x hx ↦ by
          rw [← hu_union]; exact Set.mem_iUnion.mpr ⟨N, hx⟩
        calc randomOracleMeasure (u N) + δ / 2
            ≤ randomOracleMeasure (u N) + randomOracleMeasure ((⋃ n, f n) \ u N) :=
              add_le_add le_rfl (hall N)
          _ = randomOracleMeasure (⋃ n, f n) := by
              rw [← measure_union disjoint_sdiff_self_right
                ((MeasurableSet.iUnion hfm).diff (hu_meas N)), Set.union_sdiff_cancel hsub]
      rw [← ENNReal.iSup_add, hsup] at hle_sup
      have hlt : randomOracleMeasure (⋃ n, f n) < randomOracleMeasure (⋃ n, f n) + δ / 2 :=
        ENNReal.lt_add_right (measure_ne_top _ _) hδ2.ne'
      exact not_lt_of_ge hle_sup hlt
    obtain ⟨N, hN⟩ := hexN
    have hstep_pos : 0 < δ / (2 * (N + 1 : ℕ)) :=
      ENNReal.div_pos hδ.ne' (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))
    choose C hC_mem hC_lt using fun n : Fin N ↦ (hf n.val).2 (δ / (2 * (N + 1 : ℕ))) hstep_pos
    -- Finite union of measurable cylinders is a measurable cylinder!
    let Cfin : Set Oracle := ⋃ n : Fin N, C n
    have hCfin_mem : Cfin ∈ measurableCylinders (fun _ : List Bool ↦ Bool) := by
      have hgen : ∀ (k : ℕ) (g : Fin k → Set Oracle),
          (∀ i, g i ∈ measurableCylinders (fun _ : List Bool ↦ Bool)) →
          (⋃ i : Fin k, g i) ∈ measurableCylinders (fun _ : List Bool ↦ Bool) := by
        intro k
        induction k with
        | zero =>
          intro g _
          simpa using empty_mem_measurableCylinders (fun _ : List Bool ↦ Bool)
        | succ k ih =>
          intro g hg
          have hun : (⋃ i : Fin (k + 1), g i) = g 0 ∪ ⋃ i : Fin k, g i.succ := by
            ext x; simp only [Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hi⟩
              exact Fin.cases (motive := fun i ↦ x ∈ g i → x ∈ g 0 ∨ ∃ j : Fin k, x ∈ g j.succ)
                Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi
            · rintro (h0 | ⟨j, hj⟩)
              · exact ⟨0, h0⟩
              · exact ⟨j.succ, hj⟩
          rw [hun]
          exact union_mem_measurableCylinders (hg 0) (ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ))
      exact hgen N C hC_mem
    refine ⟨Cfin, hCfin_mem, ?_⟩
    -- Triangle inequality for symmetric difference against the finite cylinder union.
    have hsub : symmDiff (⋃ n, f n) Cfin ⊆
        ((⋃ n, f n) \ u N) ∪ ⋃ n : Fin N, symmDiff (f n.val) (C n) := by
      intro x hx
      rw [Set.mem_symmDiff] at hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · by_cases hxu : x ∈ u N
        · right
          simp only [u, Set.mem_iUnion, exists_prop] at hxu
          obtain ⟨n, hn, hxn⟩ := hxu
          refine Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Set.mem_symmDiff.mpr (Or.inl ⟨hxn, ?_⟩)⟩
          intro hxc
          exact hx2 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hxc⟩)
        · exact Or.inl ⟨hx1, hxu⟩
      · right
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx1
        refine Set.mem_iUnion.mpr ⟨n, Set.mem_symmDiff.mpr (Or.inr ⟨hxn, ?_⟩)⟩
        intro hxf
        exact hx2 (Set.mem_iUnion.mpr ⟨n.val, hxf⟩)
    have hsum_lt : randomOracleMeasure (⋃ n : Fin N, symmDiff (f n.val) (C n)) < δ / 2 := by
      calc randomOracleMeasure (⋃ n : Fin N, symmDiff (f n.val) (C n))
          ≤ ∑ n : Fin N, randomOracleMeasure (symmDiff (f n.val) (C n)) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _n : Fin N, (δ / (2 * (N + 1 : ℕ))) :=
            Finset.sum_le_sum fun n _ ↦ (hC_lt n).le
        _ = (N : ℝ≥0∞) * (δ / (2 * (N + 1 : ℕ))) := by simp
        _ = ((N : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) * (δ / 2) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
            ring
        _ < 1 * (δ / 2) := by
            have hlt1 : (N : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
              rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by positivity))
                (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
              exact_mod_cast Nat.lt_succ_self N
            have hne_r : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδtop (by norm_num)
            rw [mul_comm, mul_comm (1 : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_right hδ2.ne' hne_r hlt1
        _ = δ / 2 := one_mul _
    calc randomOracleMeasure (symmDiff (⋃ n, f n) Cfin)
        ≤ randomOracleMeasure (((⋃ n, f n) \ u N) ∪ ⋃ n : Fin N, symmDiff (f n.val) (C n)) :=
          measure_mono hsub
      _ ≤ randomOracleMeasure ((⋃ n, f n) \ u N) +
            randomOracleMeasure (⋃ n : Fin N, symmDiff (f n.val) (C n)) :=
          measure_union_le _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hN hsum_lt
      _ = δ := ENNReal.add_halves δ
  -- Now `𝒢` is a σ-algebra containing `measurableCylinders`, hence contains every measurable set!
  let m𝒢 : MeasurableSpace Oracle :=
    { MeasurableSet' := fun E ↦ E ∈ 𝒢
      measurableSet_empty := h𝒢_empty
      measurableSet_compl := h𝒢_compl
      measurableSet_iUnion := h𝒢_iUnion }
  have hle : (MeasurableSpace.pi : MeasurableSpace Oracle) ≤ m𝒢 := by
    rw [← generateFrom_measurableCylinders (α := fun _ : List Bool ↦ Bool)]
    refine MeasurableSpace.generateFrom_le fun C hC ↦ ?_
    exact ⟨MeasurableSet.of_mem_measurableCylinders hC, fun δ hδ ↦ ⟨C, hC, by simpa using hδ⟩⟩
  exact (hle B hB).2 η hη

/-- **Finite-cylinder density lemma** (foundation for Bennett–Gill): any measurable event `E` on
`randomOracleMeasure` with `randomOracleMeasure E > 0` admits a finite cylinder atom
`cylinderAtom S v` on which `E` has conditional density strictly greater than `1 - ε`. -/
theorem exists_cylinder_atom_density {E : Set Oracle} (hE : MeasurableSet E)
    (hpos : 0 < randomOracleMeasure E) {ε : ℝ≥0∞} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (S : Finset (List Bool)) (v : S → Bool),
      (1 - ε) * randomOracleMeasure (cylinderAtom S v) <
        randomOracleMeasure (E ∩ cylinderAtom S v) := by
  classical
  -- Choose `η := (ε / 2) * μ E` (positive since `ε > 0` and `μ E > 0`).
  have hE_ne_top : randomOracleMeasure E ≠ ⊤ := measure_ne_top _ _
  have hε_ne_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  let η : ℝ≥0∞ := (ε / 2) * randomOracleMeasure E
  have hη_pos : 0 < η := ENNReal.mul_pos (ENNReal.div_pos hε.ne' (by simp)).ne' hpos.ne'
  obtain ⟨C, hC_cyl, hdiff⟩ := exists_measurableCylinder_symmDiff_lt hE hη_pos
  have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC_cyl
  obtain ⟨S, U, _, rfl⟩ := (mem_measurableCylinders C).mp hC_cyl
  -- Work in `ℝ` via `.toReal` for crisp arithmetic on `μ E, μ C, μ (E ∩ C)`.
  set μE := (randomOracleMeasure E).toReal
  set μC := (randomOracleMeasure (cylinder S U)).toReal
  set μEC := (randomOracleMeasure (E ∩ cylinder S U)).toReal
  set μCE := (randomOracleMeasure (cylinder S U \ E)).toReal
  set μEC' := (randomOracleMeasure (E \ cylinder S U)).toReal
  set εr := ε.toReal
  have hμE_pos : 0 < μE := ENNReal.toReal_pos hpos.ne' hE_ne_top
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_ne_top
  have hεr_le1 : εr ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hε1
    simpa using this
  have hdiff_r : (randomOracleMeasure (symmDiff E (cylinder S U))).toReal < (εr / 2) * μE := by
    have hlt := ENNReal.toReal_strict_mono
      (ENNReal.mul_ne_top (ENNReal.div_ne_top hε_ne_top (by norm_num)) hE_ne_top) hdiff
    simpa [η, ENNReal.toReal_mul, ENNReal.toReal_div, μE, εr] using hlt
  have hCE_lt : μCE < (εr / 2) * μE := by
    have hle : randomOracleMeasure (cylinder S U \ E) ≤
        randomOracleMeasure (symmDiff E (cylinder S U)) :=
      measure_mono (fun x hx ↦ Set.mem_symmDiff.mpr (Or.inr hx))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans_lt hdiff_r
  have hEC'_lt : μEC' < (εr / 2) * μE := by
    have hle : randomOracleMeasure (E \ cylinder S U) ≤
        randomOracleMeasure (symmDiff E (cylinder S U)) :=
      measure_mono (fun x hx ↦ Set.mem_symmDiff.mpr (Or.inl hx))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans_lt hdiff_r
  have hE_split : μE = μEC + μEC' := by
    have hd : Disjoint (E ∩ cylinder S U) (E \ cylinder S U) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h := measure_union (μ := randomOracleMeasure) hd (hE.diff hCm)
    rw [Set.inter_union_sdiff] at h
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  have hC_split : μC = μEC + μCE := by
    have hd : Disjoint (E ∩ cylinder S U) (cylinder S U \ E) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have h := measure_union (μ := randomOracleMeasure) hd (hCm.diff hE)
    have hun : (E ∩ cylinder S U) ∪ (cylinder S U \ E) = cylinder S U := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    rw [hun] at h
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  have hμEC_pos : (1 - εr / 2) * μE < μEC := by linarith
  have hμC_gt : (1 - εr / 2) * μE < μC := by
    have hCE_nn : 0 ≤ μCE := ENNReal.toReal_nonneg
    linarith
  have hstrict : (1 - εr) * μC < μEC := by
    have h1 : μCE < εr * μC := by
      have h2 : (εr / 2) * μE ≤ εr * ((1 - εr / 2) * μE) := by
        have : 1 / 2 ≤ 1 - εr / 2 := by linarith
        nlinarith [mul_pos hεr_pos hμE_pos]
      nlinarith
    linarith
  -- Decompose `cylinder S U` into its finite disjoint atoms `cylinderAtom S v` (`v ∈ U.toFinset`).
  have hBU : cylinder S U = ⋃ v ∈ U.toFinset, cylinderAtom S v := by
    ext O; simp [cylinder, cylinderAtom]
  have hdisj : Set.PairwiseDisjoint (U.toFinset : Set (S → Bool)) (cylinderAtom S) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (cylinderAtom S u₁) (cylinderAtom S u₂)
    rw [Set.disjoint_left]
    intro O h1 h2
    exact hne (h1.symm.trans h2)
  have hdisjE : Set.PairwiseDisjoint (U.toFinset : Set (S → Bool))
      (fun v ↦ E ∩ cylinderAtom S v) := fun u₁ h1 u₂ h2 hne ↦
    (hdisj h1 h2 hne).mono Set.inter_subset_right Set.inter_subset_right
  have hEC_un : E ∩ cylinder S U = ⋃ v ∈ U.toFinset, E ∩ cylinderAtom S v := by
    rw [hBU, Set.inter_iUnion₂]
  have hsumC : μC = ∑ v ∈ U.toFinset, (randomOracleMeasure (cylinderAtom S v)).toReal := by
    change (randomOracleMeasure (cylinder S U)).toReal = _
    rw [hBU, measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cylinderAtom S v),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hsumEC : μEC = ∑ v ∈ U.toFinset, (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    change (randomOracleMeasure (E ∩ cylinder S U)).toReal = _
    rw [hEC_un, measure_biUnion_finset hdisjE (fun v _ ↦ hE.inter (measurableSet_cylinderAtom S v)),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rw [hsumC, hsumEC, Finset.mul_sum] at hstrict
  have hex : ∃ v ∈ U.toFinset,
      (1 - εr) * (randomOracleMeasure (cylinderAtom S v)).toReal <
        (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (Finset.sum_le_sum hall) hstrict
  obtain ⟨v, _, hv⟩ := hex
  refine ⟨S, v, ?_⟩
  rw [← ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (measure_ne_top _ _))
    (measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hε1 ENNReal.one_ne_top, ENNReal.toReal_one]
  exact hv

/-! ### Part 4: Canonical Countable Enumeration of Clocked Oracle PTMs -/

/-- Canonical finite-state clocked oracle PTM with state type `Fin q` and single oracle channel
`Unit`. Because `(k, q, c, d)` range over `ℕ` and the transition table over `Fin q` is finite,
`OraclePTMCode` is countable. -/
structure OraclePTMCode where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Number of control states. -/
  q : ℕ
  /-- Polynomial clock coefficient. -/
  c : ℕ
  /-- Polynomial clock degree. -/
  d : ℕ
  /-- Finite-control fair-coin oracle Turing machine on `Fin q`. -/
  machine : Turing.MultiTapePTM k Bool (Fin q) Unit

/-- Acceptance probability of a canonical `OraclePTMCode` on input `x` and oracle `O` (decoding
`encBool true = [true]` as acceptance). -/
noncomputable def OraclePTMCode.acceptProb (code : OraclePTMCode) (O : Oracle)
    (x : List Bool) : ℝ :=
  (((ProbOracleComp.runWith (oracleHandler O)
    (code.machine.runOracle (code.c * (x.length + 1) ^ code.d) x) ()).map Prod.fst)
      (encBool true)).toReal

lemma OraclePTMCode.acceptProb_eq (code : OraclePTMCode) (O : Oracle) (x : List Bool) :
    code.acceptProb O x =
      (((ProbOracleComp.runWith (oracleHandler O)
        (code.machine.runOracle (code.c * (x.length + 1) ^ code.d) x) ()).map Prod.fst)
          (encBool true)).toReal := by rfl

instance instFiniteMultiTapeMachineAction (k q : ℕ) :
    Finite (Turing.MultiTapeMachine.Action k Bool (Fin q) Unit) := by
  let f : Turing.MultiTapeMachine.Action k Bool (Fin q) Unit →
      (Turing.Action k Bool (Fin q) × (Unit → Option Bool) × (Unit → SignType)) ⊕
        (Unit × Fin q) := fun a ↦
    match a with
    | .step act sym mov => Sum.inl (act, sym, mov)
    | .query op next => Sum.inr (op, next)
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hab
    · rcases hab with ⟨rfl, rfl, rfl⟩; rfl
    · rcases hab with ⟨_, rfl⟩; congr
  have : Finite (Turing.Action k Bool (Fin q)) := by
    let g : Turing.Action k Bool (Fin q) →
        SignType × (Fin k → Option (Option Bool) × SignType) × Option Bool × Option (Fin q) :=
      fun a ↦ (a.inputTape, a.workTapes, a.output, a.state)
    have hg : Function.Injective g := by
      intro a b hab
      rcases a with ⟨it₁, wt₁, out₁, st₁⟩
      rcases b with ⟨it₂, wt₂, out₂, st₂⟩
      simp only [g, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl, rfl, rfl⟩; rfl
    exact Finite.of_injective g hg
  exact Finite.of_injective f hf

instance instFiniteMultiTapePTMFin (k q : ℕ) :
    Finite (Turing.MultiTapePTM k Bool (Fin q) Unit) := by
  classical
  let Dom := Fin q × Option Bool × (Fin k → Option Bool) × (Unit → Option Bool) × Bool
  have hact : Fintype (Turing.MultiTapeMachine.Action k Bool (Fin q) Unit) := Fintype.ofFinite _
  have hfun : Fintype (Dom → Turing.MultiTapeMachine.Action k Bool (Fin q) Unit) :=
    @Pi.instFintype Dom (fun _ ↦ Turing.MultiTapeMachine.Action k Bool (Fin q) Unit)
      (Classical.decEq Dom) inferInstance (fun _ ↦ hact)
  have hfin_cod : Finite (Fin q × (Dom → Turing.MultiTapeMachine.Action k Bool (Fin q) Unit)) :=
    (@instFintypeProd (Fin q) (Dom → Turing.MultiTapeMachine.Action k Bool (Fin q) Unit)
      inferInstance hfun).finite
  let f : Turing.MultiTapePTM k Bool (Fin q) Unit →
      Fin q × (Dom → Turing.MultiTapeMachine.Action k Bool (Fin q) Unit) :=
    fun m ↦ (m.initial, fun d ↦ m.tr d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
  have hf : Function.Injective f := by
    intro m₁ m₂ h
    rcases m₁ with ⟨init₁, tr₁⟩
    rcases m₂ with ⟨init₂, tr₂⟩
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, htr⟩
    congr 1
    funext s inp work ans b
    exact congrFun htr (s, inp, work, ans, b)
  exact @Finite.of_injective _ _ hfin_cod f hf

instance instCountableOraclePTMCode : Countable OraclePTMCode := by
  let f : OraclePTMCode → (k : ℕ) × (q : ℕ) × (c : ℕ) × (d : ℕ) ×
      Turing.MultiTapePTM k Bool (Fin q) Unit :=
    fun x ↦ ⟨x.k, x.q, x.c, x.d, x.machine⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a; cases b; cases h; rfl
  exact Function.Injective.countable hf

/-- Every strict oracle PPT Boolean program `M` has the exact same acceptance probability (for all
oracles `O` and all inputs `x`) as some canonical `code : OraclePTMCode`. -/
theorem exists_oraclePTMCode_of_isOraclePPTOn {M : List Bool → WordOracleComp Unit Bool}
    (hM : IsOraclePPTOn (Operation := Unit) encBits encBool M) :
    ∃ code : OraclePTMCode, ∀ O x, oracleAcceptProb M O x = code.acceptProb O x := by
  obtain ⟨_, k, Control, hfin, machine, c, d, hrun⟩ := hM
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin Control
  let machine' : Turing.MultiTapePTM k Bool (Fin q) Unit :=
    { initial := e machine.initial
      tr := fun s inp work ans b ↦
        Turing.MultiTapeMachine.Action.mapState e (machine.tr (e.symm s) inp work ans b) }
  refine ⟨⟨k, q, c, d, machine'⟩, fun O x ↦ ?_⟩
  have hsim : machine'.runOracle (c * (x.length + 1) ^ d) x =
      machine.runOracle (c * (x.length + 1) ^ d) x := by
    change Turing.MultiTapeMachine.runFrom machine'
        (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
        (c * (x.length + 1) ^ d) (machine'.initialConfig x) =
      Turing.MultiTapeMachine.runFrom machine
        (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w))
        (c * (x.length + 1) ^ d) (machine.initialConfig x)
    unfold Turing.MultiTapeMachine.runFrom
    have hcfg : machine'.initialConfig x =
        Turing.MultiTapeMachine.Config.mapState e (machine.initialConfig x) := rfl
    rw [hcfg, Turing.MultiTapeMachine.runConfigFrom_mapState machine machine'
      (fun choices ↦ choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun f ch ↦ by rw [Functor.map_map]; rfl)
      (fun op w ↦ ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) (op, w)) e
      (fun s inp work ans ↦ by
        funext b
        change Turing.MultiTapeMachine.Action.mapState e
            (machine.tr (e.symm (e s)) inp work ans b) =
          Turing.MultiTapeMachine.Action.mapState e (machine.tr s inp work ans b)
        simp [e.symm_apply_apply])
      (c * (x.length + 1) ^ d) (machine.initialConfig x), Functor.map_map]
    rfl
  unfold oracleAcceptProb OraclePTMCode.acceptProb
  have hptm := hrun x Unit (oracleHandler O) ()
  rw [show encBits x = x from rfl] at hptm
  have hmap := congrArg (PMF.map Prod.fst) hptm
  rw [ProbOracleComp.runWith_map, PMF.map_comp] at hmap
  have hlhs : (ProbOracleComp.runWith (oracleHandler O) (M x) ()).map
        (Prod.fst ∘ Prod.map encBool id) =
      ((ProbOracleComp.runWith (oracleHandler O) (M x) ()).map Prod.fst).map encBool := by
    rw [PMF.map_comp]; rfl
  rw [hlhs] at hmap
  have hval := congrArg (fun μ ↦ (μ (encBool true)).toReal) hmap
  have hinj : (((ProbOracleComp.runWith (oracleHandler O) (M x) ()).map Prod.fst).map encBool)
      (encBool true) =
      ((ProbOracleComp.runWith (oracleHandler O) (M x) ()).map Prod.fst) true := by
    rw [PMF.map_apply, tsum_eq_single true]
    · simp
    · intro b hb
      have : encBool true ≠ encBool b := fun h ↦ hb (encBool.injective h).symm
      simp only [this, ↓reduceIte]
  rw [hinj] at hval
  simpa [hsim] using hval

end Papers.arxiv_2608_19158
