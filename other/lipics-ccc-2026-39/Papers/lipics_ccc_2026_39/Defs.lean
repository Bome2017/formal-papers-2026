module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Computability.QueryComplexity.RelationalYao
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Definitions for Faux Determinism

This module defines the query-complexity model of faux determinism from
Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), built on the canonical decision-tree, bit-string, and
quantum value-query carriers in `PaperLib.Computability.QueryComplexity` and `CslibFrontier`.

## Main definitions

- `SearchRel`, `SearchRel.dom`, `IsAdversarialInput`: search problems on `n`-bit inputs.
- `AdversaryQueriesInDom`, `advSuccessProb`, `IsFauxDet`: classical `(q, ε)`-faux determinism
  (Definition 8).
- `QuantumAdversary`, `qAdvSuccessProb`, `qAdvExpectedSuccessProb`, `IsQuantumFauxDet`:
  quantum-secure `(q, ε)`-faux determinism via XOR value-query oracles (Definition 9).
- `IsPolyLog`, `IsNegligible`, `IsQuasiPolyLower`, `IsSuperPoly`, `InFNP`, `InFBPP`, `InPseudoP`,
  `InFauxP`, `InQFauxP`: asymptotic complexity classes in the query model.
- `findOneRel`: the `FIND1` search problem (Definition 10).
- `IsPartialSensitiveBlock`, `partialBlockSensitivityAt`, `partialBlockSensitivity`, `findBSRel`:
  block sensitivity for partial functions and the `findBS^s` problem (Section 2.2, Definition 25).
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString Cslib.Quantum QueryComplexity

/-! ### Search problems and query algorithms -/

/-- A search problem on `n`-bit inputs with output alphabet `O`. -/
@[nolint defsWithUnderscore]
abbrev SearchRel (n : ℕ) (O : Type*) : Type _ :=
  BitString n → O → Prop

/-- The domain (promise) of a search problem `R`: inputs admitting at least one valid output. -/
@[nolint defsWithUnderscore]
def SearchRel.dom {n : ℕ} {O : Type*} (R : SearchRel n O) : Set (BitString n) :=
  { x | ∃ y, R x y }

lemma mem_dom_iff {n : ℕ} {O : Type*} {R : SearchRel n O} {x : BitString n} :
    x ∈ R.dom ↔ ∃ y, R x y :=
  Iff.rfl

/-- An input `x` is adversarial for a decision tree `T` with respect to `R` if `x ∈ dom(R)` and
`T[x] ∉ R(x)` (Section 2.3). -/
@[nolint defsWithUnderscore]
def IsAdversarialInput {n : ℕ} {O : Type*} (R : SearchRel n O)
    (T : DTree (Fin n) Bool O) (x : BitString n) : Prop :=
  x ∈ R.dom ∧ ¬ R x (T.eval x)

lemma isAdversarialInput_iff {n : ℕ} {O : Type*} {R : SearchRel n O}
    {T : DTree (Fin n) Bool O} {x : BitString n} :
    IsAdversarialInput R T x ↔ x ∈ R.dom ∧ ¬ R x (T.eval x) :=
  Iff.rfl

/-- A deterministic verifier of depth at most `v` for `R`: for each output `y : O`, there is a
decision tree `V y` of depth `≤ v` accepting `x ∈ R.dom` iff `R x y` (Section 2.2). -/
@[nolint defsWithUnderscore]
def HasVerifierDepth {n : ℕ} {O : Type*} (R : SearchRel n O) (v : ℕ) : Prop :=
  ∀ y : O, ∃ V : DTree (Fin n) Bool Bool, V.depth ≤ v ∧ ∀ x ∈ R.dom, V.eval x = true ↔ R x y

lemma hasVerifierDepth_iff {n : ℕ} {O : Type*} {R : SearchRel n O} {v : ℕ} :
    HasVerifierDepth R v ↔
      ∀ y : O, ∃ V : DTree (Fin n) Bool Bool,
        V.depth ≤ v ∧ ∀ x ∈ R.dom, V.eval x = true ↔ R x y :=
  Iff.rfl

/-- A randomized decision tree `𝒯` solves `R` with error at most `ε` on `dom(R)` (Section 2.2). -/
@[nolint defsWithUnderscore]
def IsRandSolver {n : ℕ} {O : Type*} (R : SearchRel n O) (ε : ℝ)
    (𝒯 : RandDTree (Fin n) Bool O) : Prop :=
  ∀ x ∈ R.dom, 𝒯.errorProb R x ≤ ε

lemma isRandSolver_iff {n : ℕ} {O : Type*} {R : SearchRel n O} {ε : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} :
    IsRandSolver R ε 𝒯 ↔ ∀ x ∈ R.dom, 𝒯.errorProb R x ≤ ε :=
  Iff.rfl

/-- A randomized decision tree `𝒯` is `ε`-pseudodeterministic for `R` if every `x ∈ dom(R)` has a
canonical valid output `f x` produced by `𝒯` except with probability at most `ε` (Section 2.2). -/
@[nolint defsWithUnderscore]
def IsPseudoDetSolver {n : ℕ} {O : Type*} (R : SearchRel n O) (ε : ℝ)
    (𝒯 : RandDTree (Fin n) Bool O) : Prop :=
  ∀ x ∈ R.dom, ∃ y : O, R x y ∧
    (𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval x ≠ y }).toReal ≤ ε

lemma isPseudoDetSolver_iff {n : ℕ} {O : Type*} {R : SearchRel n O} {ε : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} :
    IsPseudoDetSolver R ε 𝒯 ↔
      ∀ x ∈ R.dom, ∃ y : O, R x y ∧
        (𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval x ≠ y }).toReal ≤ ε :=
  Iff.rfl

/-! ### Classical faux determinism (Definition 8) -/

/-- Predicate asserting that every query node of a deterministic adversary `A` queries an input in
the promise `dom(R)`. -/
inductive AdversaryQueriesInDom {n : ℕ} {O : Type*} (R : SearchRel n O) :
    DTree (BitString n) O (BitString n) → Prop
  | leaf (x : BitString n) : AdversaryQueriesInDom R (.leaf x)
  | node (x : BitString n) (hx : x ∈ R.dom) (k : O → DTree (BitString n) O (BitString n))
      (hk : ∀ y, AdversaryQueriesInDom R (k y)) :
      AdversaryQueriesInDom R (.node x k)

/-- The success probability of a deterministic adversary `A` against a distribution `𝒯` over
decision trees on search problem `R`: `Pr_{T ~ 𝒯}[x ← A[T]; x ∈ dom(R) ∧ T[x] ∉ R(x)]`. -/
@[nolint defsWithUnderscore]
noncomputable def advSuccessProb {n : ℕ} {O : Type*} (R : SearchRel n O)
    (𝒯 : RandDTree (Fin n) Bool O) (A : DTree (BitString n) O (BitString n)) : ℝ :=
  (𝒯.dist.toOuterMeasure
    { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) }).toReal

lemma advSuccessProb_eq {n : ℕ} {O : Type*} (R : SearchRel n O)
    (𝒯 : RandDTree (Fin n) Bool O) (A : DTree (BitString n) O (BitString n)) :
    advSuccessProb R 𝒯 A =
      (𝒯.dist.toOuterMeasure
        { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) }).toReal := by
  unfold advSuccessProb; rfl

lemma advSuccessProb_nonneg {n : ℕ} {O : Type*} (R : SearchRel n O)
    (𝒯 : RandDTree (Fin n) Bool O) (A : DTree (BitString n) O (BitString n)) :
    0 ≤ advSuccessProb R 𝒯 A :=
  ENNReal.toReal_nonneg

lemma advSuccessProb_le_one {n : ℕ} {O : Type*} (R : SearchRel n O)
    (𝒯 : RandDTree (Fin n) Bool O) (A : DTree (BitString n) O (BitString n)) :
    advSuccessProb R 𝒯 A ≤ 1 := by
  unfold advSuccessProb
  have hle : 𝒯.dist.toOuterMeasure
      { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) } ≤ 1 :=
    (𝒯.dist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Classical `(q, ε)`-faux determinism at input length `n` (Definition 8): every deterministic
adversary `A` making fewer than `q` queries in `dom(R)` finds an adversarial input with probability
at most `ε`. -/
@[nolint defsWithUnderscore]
def IsFauxDet {n : ℕ} {O : Type*} (R : SearchRel n O) (q ε : ℝ)
    (𝒯 : RandDTree (Fin n) Bool O) : Prop :=
  ∀ A : DTree (BitString n) O (BitString n),
    AdversaryQueriesInDom R A →
    (∀ f : BitString n → O, (A.cost f : ℝ) < q) →
    advSuccessProb R 𝒯 A ≤ ε

lemma isFauxDet_iff {n : ℕ} {O : Type*} {R : SearchRel n O} {q ε : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} :
    IsFauxDet R q ε 𝒯 ↔
      ∀ A : DTree (BitString n) O (BitString n),
        AdversaryQueriesInDom R A →
        (∀ f : BitString n → O, (A.cost f : ℝ) < q) →
        advSuccessProb R 𝒯 A ≤ ε :=
  Iff.rfl

lemma isFauxDet_mono {n : ℕ} {O : Type*} {R : SearchRel n O} {q₁ q₂ ε₁ ε₂ : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} (h : IsFauxDet R q₂ ε₁ 𝒯)
    (hq : q₁ ≤ q₂) (hε : ε₁ ≤ ε₂) : IsFauxDet R q₁ ε₂ 𝒯 :=
  fun A hdom hcost => (h A hdom fun f => lt_of_lt_of_le (hcost f) hq).trans hε

/-! ### Quantum-secure faux determinism (Definition 9) -/

/-- Binary vector space `(Fin b → ZMod 2)` representing `b`-bit strings under bitwise XOR (`+`),
where every element is self-inverse (`v + v = 0`). -/
@[nolint defsWithUnderscore]
abbrev XorReg (b : ℕ) : Type :=
  Fin b → ZMod 2

/-- Classical oracle table for a decision tree `T` with respect to promise `dom(R)` and binary
output encoding `enc : O → XorReg b`: returns `enc (T[x])` for `x ∈ dom(R)` and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oracleTable {n b : ℕ} {O : Type*} (R : SearchRel n O) (enc : O →
  XorReg b)
    (T : DTree (Fin n) Bool O) (x : BitString n) : XorReg b :=
  by classical exact if x ∈ R.dom then enc (T.eval x) else 0

lemma oracleTable_of_mem {n b : ℕ} {O : Type*} {R : SearchRel n O} {enc : O → XorReg b}
    {T : DTree (Fin n) Bool O} {x : BitString n} (hx : x ∈ R.dom) :
    oracleTable R enc T x = enc (T.eval x) := by
  classical simp [oracleTable, hx]

lemma oracleTable_of_not_mem {n b : ℕ} {O : Type*} {R : SearchRel n O} {enc : O → XorReg b}
    {T : DTree (Fin n) Bool O} {x : BitString n} (hx : x ∉ R.dom) :
    oracleTable R enc T x = 0 := by
  classical simp [oracleTable, hx]

/-- A `q`-query quantum adversary with input register `BitString n`, `b`-qubit output register
`XorReg b`, and finite workspace `W`, making `q` calls to the XOR oracle unitary `O^T`
(Definition 9). -/
@[ext] structure QuantumAdversary (n b : ℕ) (W : Type*) [Fintype W] (q : ℕ) where
  /-- Initial state `|ψ₀⟩` of unit Euclidean norm. -/
  init : ValueState (BitString n) (XorReg b) W
  /-- Normalization `‖|ψ₀⟩‖ = 1`. -/
  norm_init : ‖init‖ = 1
  /-- Interleaving unitaries `U₀, U₁, …, U_q`. -/
  unitary : ℕ → ValueState (BitString n) (XorReg b) W →ₗᵢ[ℂ] ValueState (BitString n) (XorReg b) W

attribute [nolint defsWithUnderscore] QuantumAdversary.init QuantumAdversary.unitary

/-- Final pre-measurement state `U_q O^T ⋯ U_1 O^T U_0 |init⟩` of a quantum adversary `𝒬` given
oracle access to tree `T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def QuantumAdversary.finalState {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    ValueState (BitString n) (XorReg b) W :=
  runValue (addStep (V := XorReg b)) 𝒬.unitary 𝒬.init (oracleTable R enc T) q

lemma QuantumAdversary.finalState_eq {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    𝒬.finalState R enc T =
      runValue (addStep (V := XorReg b)) 𝒬.unitary 𝒬.init (oracleTable R enc T) q :=
  rfl

lemma QuantumAdversary.norm_finalState {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    ‖𝒬.finalState R enc T‖ = 1 := by
  unfold QuantumAdversary.finalState
  rw [norm_runValue, 𝒬.norm_init]

/-- Probability `p(T) = ‖Π₁(T) |ψ⟩‖²` that measuring the input register of `𝒬.finalState R enc T`
yields an adversarial input `x ∈ dom(R)` with `T[x] ∉ R(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def qAdvSuccessProb {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) : ℝ :=
  by classical
  exact ∑ p : BitString n × XorReg b × W,
    if IsAdversarialInput R T p.1 then ‖(𝒬.finalState R enc T).ofLp p‖ ^ 2 else 0

lemma qAdvSuccessProb_eq {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    qAdvSuccessProb R enc 𝒬 T =
      by classical exact ∑ p : BitString n × XorReg b × W,
        if IsAdversarialInput R T p.1 then ‖(𝒬.finalState R enc T).ofLp p‖ ^ 2 else 0 := by
  unfold qAdvSuccessProb; rfl

lemma qAdvSuccessProb_nonneg {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    0 ≤ qAdvSuccessProb R enc 𝒬 T := by
  classical
  unfold qAdvSuccessProb
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma qAdvSuccessProb_le_one {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒬 : QuantumAdversary n b W q) (T : DTree (Fin n) Bool O) :
    qAdvSuccessProb R enc 𝒬 T ≤ 1 := by
  classical
  unfold qAdvSuccessProb
  have hle : (∑ p : BitString n × XorReg b × W,
      if IsAdversarialInput R T p.1 then ‖(𝒬.finalState R enc T).ofLp p‖ ^ 2 else 0) ≤
      ∑ p : BitString n × XorReg b × W, ‖(𝒬.finalState R enc T).ofLp p‖ ^ 2 :=
    Finset.sum_le_sum fun p _ => by
      split_ifs
      · exact le_rfl
      · positivity
  have hnorm : ∑ p : BitString n × XorReg b × W, ‖(𝒬.finalState R enc T).ofLp p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, 𝒬.norm_finalState, one_pow]
  exact hle.trans_eq hnorm

/-- Expected adversarial success probability `𝔼_{T ~ 𝒯}[p(T)]` of a quantum adversary `𝒬` against a
distribution `𝒯` over decision trees. -/
@[nolint defsWithUnderscore]
noncomputable def qAdvExpectedSuccessProb {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒯 : RandDTree (Fin n) Bool O) (𝒬 : QuantumAdversary n b W q) : ℝ :=
  ∑' T : DTree (Fin n) Bool O, (𝒯.dist T).toReal * qAdvSuccessProb R enc 𝒬 T

lemma qAdvExpectedSuccessProb_eq {n b q : ℕ} {O W : Type*} [Fintype W]
    (R : SearchRel n O) (enc : O → XorReg b)
    (𝒯 : RandDTree (Fin n) Bool O) (𝒬 : QuantumAdversary n b W q) :
    qAdvExpectedSuccessProb R enc 𝒯 𝒬 =
      ∑' T : DTree (Fin n) Bool O, (𝒯.dist T).toReal * qAdvSuccessProb R enc 𝒬 T := by
  unfold qAdvExpectedSuccessProb; rfl

/-- Quantum-secure `(q, ε)`-faux determinism at input length `n` with output encoding `enc`
(Definition 9): every quantum adversary making fewer than `q` queries to `O^T` finds an adversarial
input with expected probability at most `ε`. -/
@[nolint defsWithUnderscore]
def IsQuantumFauxDet {n b : ℕ} {O : Type*} (R : SearchRel n O) (enc : O → XorReg b)
    (q ε : ℝ) (𝒯 : RandDTree (Fin n) Bool O) : Prop :=
  ∀ (W : Type) [Fintype W] (m : ℕ), (m : ℝ) < q →
    ∀ 𝒬 : QuantumAdversary n b W m, qAdvExpectedSuccessProb R enc 𝒯 𝒬 ≤ ε

lemma isQuantumFauxDet_iff {n b : ℕ} {O : Type*} {R : SearchRel n O} {enc : O → XorReg b}
    {q ε : ℝ} {𝒯 : RandDTree (Fin n) Bool O} :
    IsQuantumFauxDet R enc q ε 𝒯 ↔
      ∀ (W : Type) [Fintype W] (m : ℕ), (m : ℝ) < q →
        ∀ 𝒬 : QuantumAdversary n b W m, qAdvExpectedSuccessProb R enc 𝒯 𝒬 ≤ ε :=
  Iff.rfl

lemma isQuantumFauxDet_mono {n b : ℕ} {O : Type*} {R : SearchRel n O} {enc : O → XorReg b}
    {q₁ q₂ ε₁ ε₂ : ℝ} {𝒯 : RandDTree (Fin n) Bool O} (h : IsQuantumFauxDet R enc q₂ ε₁ 𝒯)
    (hq : q₁ ≤ q₂) (hε : ε₁ ≤ ε₂) : IsQuantumFauxDet R enc q₁ ε₂ 𝒯 :=
  fun W _ m hm 𝒬 => (h W m (lt_of_lt_of_le hm hq) 𝒬).trans hε

/-! ### Asymptotic complexity classes (Section 2.1–2.3) -/

/-- A function `f : ℕ → ℕ` grows at most polylogarithmically: `f(n) = O(log^k n)`. -/
@[nolint defsWithUnderscore]
def IsPolyLog (f : ℕ → ℕ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k

lemma isPolyLog_iff {f : ℕ → ℕ} :
    IsPolyLog f ↔
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k :=
  Iff.rfl

/-- A function `p : ℕ → ℝ` grows at most polynomially: `p(n) = O(n^c)`. -/
@[nolint defsWithUnderscore]
def IsPoly (p : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, p n ≤ C * (n : ℝ) ^ c

lemma isPoly_iff {p : ℕ → ℝ} :
    IsPoly p ↔ ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, p n ≤ C * (n : ℝ) ^ c :=
  Iff.rfl

/-- A function `ε : ℕ → ℝ` is negligible: for every `c : ℕ`, eventually `ε(n) ≤ n^{-c}`
(Section 2.1). -/
@[nolint defsWithUnderscore]
def IsNegligible (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ (n : ℝ) ^ (-(c : ℤ))

lemma isNegligible_iff {ε : ℕ → ℝ} :
    IsNegligible ε ↔ ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ (n : ℝ) ^ (-(c : ℤ)) :=
  Iff.rfl

/-- A function `q : ℕ → ℝ` is superpolynomial: for every polynomial `p`, eventually `p(n) ≤ q(n)`.
-/
@[nolint defsWithUnderscore]
def IsSuperPoly (q : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, IsPoly p → ∀ᶠ n : ℕ in Filter.atTop, p n ≤ q n

lemma isSuperPoly_iff {q : ℕ → ℝ} :
    IsSuperPoly q ↔ ∀ p : ℕ → ℝ, IsPoly p → ∀ᶠ n : ℕ in Filter.atTop, p n ≤ q n :=
  Iff.rfl

/-- A function `q : ℕ → ℝ` grows at least quasi-polynomially: `q(n) ≥ 2^{C (log n)^{1 + δ}}`
for some `δ > 0, C > 0`. -/
@[nolint defsWithUnderscore]
def IsQuasiPolyLower (q : ℕ → ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) ≤ q n

lemma isQuasiPolyLower_iff {q : ℕ → ℝ} :
    IsQuasiPolyLower q ↔
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) ≤ q n :=
  Iff.rfl

/-- A family of search problems indexed by input length `n`. -/
@[nolint defsWithUnderscore]
abbrev SearchFamily (O : ℕ → Type*) : Type _ :=
  ∀ n : ℕ, SearchRel n (O n)

/-- Class `FNP` in the query model: verifiable in `polylog(n)` deterministic queries. -/
@[nolint defsWithUnderscore]
def InFNP {O : ℕ → Type*} (S : SearchFamily O) : Prop :=
  ∃ v : ℕ → ℕ, IsPolyLog v ∧ ∀ n, HasVerifierDepth (S n) (v n)

lemma inFNP_iff {O : ℕ → Type*} {S : SearchFamily O} :
    InFNP S ↔ ∃ v : ℕ → ℕ, IsPolyLog v ∧ ∀ n, HasVerifierDepth (S n) (v n) :=
  Iff.rfl

/-- Class `FBPP` in the query model: solvable in `polylog(n)` randomized queries with error `≤ 1/3`.
-/
@[nolint defsWithUnderscore]
def InFBPP {O : ℕ → Type*} (S : SearchFamily O) : Prop :=
  ∃ (r : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
    IsPolyLog r ∧ ∀ n, (𝒯 n).maxDepth ≤ r n ∧ IsRandSolver (S n) (1 / 3) (𝒯 n)

lemma inFBPP_iff {O : ℕ → Type*} {S : SearchFamily O} :
    InFBPP S ↔
      ∃ (r : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
        IsPolyLog r ∧ ∀ n, (𝒯 n).maxDepth ≤ r n ∧ IsRandSolver (S n) (1 / 3) (𝒯 n) :=
  Iff.rfl

/-- Class `PseudoP` in the query model: pseudodeterministically solvable in `polylog(n)` queries
with error `≤ 1/3`. -/
@[nolint defsWithUnderscore]
def InPseudoP {O : ℕ → Type*} (S : SearchFamily O) : Prop :=
  ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
    IsPolyLog d ∧ ∀ n, (𝒯 n).maxDepth ≤ d n ∧ IsPseudoDetSolver (S n) (1 / 3) (𝒯 n)

lemma inPseudoP_iff {O : ℕ → Type*} {S : SearchFamily O} :
    InPseudoP S ↔
      ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
        IsPolyLog d ∧ ∀ n, (𝒯 n).maxDepth ≤ d n ∧ IsPseudoDetSolver (S n) (1 / 3) (𝒯 n) :=
  Iff.rfl

/-- Class `FauxP` in the query model (Definition 8–9): there exists a `polylog(n)`-depth family of
distributions `𝒯` that is eventually `(p(n), ε(n))`-faux-deterministic with negligible `ε` for
every polynomial `p`. -/
@[nolint defsWithUnderscore]
def InFauxP {O : ℕ → Type*} (S : SearchFamily O) : Prop :=
  ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
    IsPolyLog d ∧ (∀ n, (𝒯 n).maxDepth ≤ d n) ∧
    ∀ p : ℕ → ℝ, IsPoly p → ∃ ε : ℕ → ℝ, IsNegligible ε ∧
      ∀ᶠ n in Filter.atTop, IsFauxDet (S n) (p n) (ε n) (𝒯 n)

lemma inFauxP_iff {O : ℕ → Type*} {S : SearchFamily O} :
    InFauxP S ↔
      ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
        IsPolyLog d ∧ (∀ n, (𝒯 n).maxDepth ≤ d n) ∧
        ∀ p : ℕ → ℝ, IsPoly p → ∃ ε : ℕ → ℝ, IsNegligible ε ∧
          ∀ᶠ n in Filter.atTop, IsFauxDet (S n) (p n) (ε n) (𝒯 n) :=
  Iff.rfl

/-- Class `QFauxP` in the query model (Definition 9): quantum-secure analogue of `FauxP` relative
to encodings `enc n : O n → XorReg (b n)`. -/
@[nolint defsWithUnderscore]
def InQFauxP {O : ℕ → Type*} (b : ℕ → ℕ) (enc : ∀ n, O n → XorReg (b n))
    (S : SearchFamily O) : Prop :=
  ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
    IsPolyLog d ∧ (∀ n, (𝒯 n).maxDepth ≤ d n) ∧
    ∀ p : ℕ → ℝ, IsPoly p → ∃ ε : ℕ → ℝ, IsNegligible ε ∧
      ∀ᶠ n in Filter.atTop, IsQuantumFauxDet (S n) (enc n) (p n) (ε n) (𝒯 n)

lemma inQFauxP_iff {O : ℕ → Type*} {b : ℕ → ℕ} {enc : ∀ n, O n → XorReg (b n)}
    {S : SearchFamily O} :
    InQFauxP b enc S ↔
      ∃ (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)),
        IsPolyLog d ∧ (∀ n, (𝒯 n).maxDepth ≤ d n) ∧
        ∀ p : ℕ → ℝ, IsPoly p → ∃ ε : ℕ → ℝ, IsNegligible ε ∧
          ∀ᶠ n in Filter.atTop, IsQuantumFauxDet (S n) (enc n) (p n) (ε n) (𝒯 n) :=
  Iff.rfl

/-! ### The `FIND1` search problem (Definition 10) -/

/-- The `FIND1_n` search problem (Definition 10): given `x ∈ {0,1}^n` with Hamming weight
`|x| ≥ n/2` (equivalently `n ≤ 2 * weight x`), find `i : Fin n` with `x i = true`. -/
@[expose, nolint defsWithUnderscore]
def findOneRel (n : ℕ) : SearchRel n (Fin n) :=
  fun x i => n ≤ 2 * BitString.weight x ∧ x i = true

lemma findOneRel_iff {n : ℕ} {x : BitString n} {i : Fin n} :
    findOneRel n x i ↔ n ≤ 2 * BitString.weight x ∧ x i = true :=
  Iff.rfl

lemma mem_dom_findOneRel_iff {n : ℕ} (hn : 0 < n) {x : BitString n} :
    x ∈ (findOneRel n).dom ↔ n ≤ 2 * BitString.weight x := by
  constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro hw
    have hpos : 0 < BitString.weight x := by omega
    rw [BitString.weight, Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, hw, (Finset.mem_filter.mp hi).2⟩

/-! ### Block sensitivity for partial functions and `findBS^s` (Section 2.2, Definition 25) -/

/-- A subset `B ⊆ Fin n` is a sensitive block of a partial function `f` (on domain `D`) at `x` if
flipping `B` stays in `D` and changes the value of `f`. -/
@[nolint defsWithUnderscore]
def IsPartialSensitiveBlock {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) (x : BitString n) (B : Finset (Fin n)) : Prop :=
  BitString.flipOn B x ∈ D ∧ f (BitString.flipOn B x) ≠ f x

lemma isPartialSensitiveBlock_iff {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {B : Finset (Fin n)} :
    IsPartialSensitiveBlock D f x B ↔ BitString.flipOn B x ∈ D ∧ f (BitString.flipOn B x) ≠ f x :=
  Iff.rfl

lemma IsPartialSensitiveBlock.nonempty {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {B : Finset (Fin n)}
    (hB : IsPartialSensitiveBlock D f x B) : B.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hflip : BitString.flipOn B x = x := by
    funext i
    simp [h, BitString.flipOn_apply]
  exact hB.2 (by rw [hflip])

/-- `f` has block sensitivity at least `b` on `x` (over domain `D`) if there exist `b` pairwise
disjoint sensitive blocks at `x`. -/
@[nolint defsWithUnderscore]
def HasBlockSensitivityAtLeast {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) (x : BitString n) (b : ℕ) : Prop :=
  ∃ blocks : Fin b → Finset (Fin n),
    Pairwise (Function.onFun Disjoint blocks) ∧
    ∀ j : Fin b, IsPartialSensitiveBlock D f x (blocks j)

lemma hasBlockSensitivityAtLeast_iff {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {b : ℕ} :
    HasBlockSensitivityAtLeast D f x b ↔
      ∃ blocks : Fin b → Finset (Fin n),
        Pairwise (Function.onFun Disjoint blocks) ∧
        ∀ j : Fin b, IsPartialSensitiveBlock D f x (blocks j) :=
  Iff.rfl

lemma HasBlockSensitivityAtLeast.le_length {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {b : ℕ}
    (h : HasBlockSensitivityAtLeast D f x b) : b ≤ n := by
  obtain ⟨blocks, hdisj, hsens⟩ := h
  have hne : ∀ j : Fin b, (blocks j).Nonempty := fun j => (hsens j).nonempty
  choose pick hpick using hne
  have hinj : Function.Injective pick := by
    intro j₁ j₂ heq
    by_contra hne'
    have hd := hdisj hne'
    exact Finset.disjoint_left.mp hd (hpick j₁) (heq ▸ hpick j₂)
  simpa using Fintype.card_le_of_injective pick hinj

lemma HasBlockSensitivityAtLeast.mono {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {b₁ b₂ : ℕ}
    (h : HasBlockSensitivityAtLeast D f x b₂) (hle : b₁ ≤ b₂) :
    HasBlockSensitivityAtLeast D f x b₁ := by
  obtain ⟨blocks, hdisj, hsens⟩ := h
  refine ⟨fun j => blocks ⟨j.1, lt_of_lt_of_le j.2 hle⟩, ?_, fun j => hsens _⟩
  intro j₁ j₂ hne
  exact hdisj (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))

/-- Block sensitivity `bs(f, x)` of a partial function `f` on domain `D` at input `x`
(Section 2.2). -/
@[nolint defsWithUnderscore]
noncomputable def partialBlockSensitivityAt {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) (x : BitString n) : ℕ :=
  sSup { b : ℕ | HasBlockSensitivityAtLeast D f x b }

lemma partialBlockSensitivityAt_eq {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) (x : BitString n) :
    partialBlockSensitivityAt D f x = sSup { b : ℕ | HasBlockSensitivityAtLeast D f x b } := by
  unfold partialBlockSensitivityAt; rfl

lemma bddAbove_hasBlockSensitivityAtLeast {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) (x : BitString n) :
    BddAbove { b : ℕ | HasBlockSensitivityAtLeast D f x b } :=
  ⟨n, fun _ hb => hb.le_length⟩

lemma le_partialBlockSensitivityAt_iff {n : ℕ} {O : Type*} {D : Set (BitString n)}
    {f : BitString n → O} {x : BitString n} {b : ℕ} :
    b ≤ partialBlockSensitivityAt D f x ↔ HasBlockSensitivityAtLeast D f x b := by
  unfold partialBlockSensitivityAt
  constructor
  · intro hle
    have hne : { k : ℕ | HasBlockSensitivityAtLeast D f x k }.Nonempty :=
      ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hmem := Nat.sSup_mem hne (bddAbove_hasBlockSensitivityAtLeast D f x)
    exact hmem.mono hle
  · intro hb
    exact le_csSup (bddAbove_hasBlockSensitivityAtLeast D f x) hb

/-- Overall block sensitivity `bs(f) = max_{x ∈ D} bs(f, x)` of a partial function `f` on `D`. -/
@[nolint defsWithUnderscore]
noncomputable def partialBlockSensitivity {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) : ℕ :=
  sSup { partialBlockSensitivityAt D f x | x ∈ D }

lemma partialBlockSensitivity_eq {n : ℕ} {O : Type*} (D : Set (BitString n))
    (f : BitString n → O) :
    partialBlockSensitivity D f = sSup { partialBlockSensitivityAt D f x | x ∈ D } := by
  unfold partialBlockSensitivity; rfl

/-- Promise of `findBS^s` (Definition 25): oracle `f : BitString n → Fin n` solves `FIND1_n` on
every input of Hamming weight at least `n / 2`. -/
@[nolint defsWithUnderscore]
def SolvesFindOne (n : ℕ) (f : BitString n → Fin n) : Prop :=
  ∀ x : BitString n, n ≤ 2 * BitString.weight x → x (f x) = true

lemma solvesFindOne_iff {n : ℕ} {f : BitString n → Fin n} :
    SolvesFindOne n f ↔ ∀ x : BitString n, n ≤ 2 * BitString.weight x → x (f x) = true :=
  Iff.rfl

/-- Valid output of `findBS^s` (Definition 25) on oracle `f`: an input `x` of Hamming weight at
least `n / 2` where `f` has block sensitivity at least `s` (over the `FIND1_n` promise). -/
@[nolint defsWithUnderscore]
def FindBSValid (n s : ℕ) (f : BitString n → Fin n) (x : BitString n) : Prop :=
  n ≤ 2 * BitString.weight x ∧ s ≤ partialBlockSensitivityAt (findOneRel n).dom f x

lemma findBSValid_iff {n s : ℕ} {f : BitString n → Fin n} {x : BitString n} :
    FindBSValid n s f x ↔
      n ≤ 2 * BitString.weight x ∧ s ≤ partialBlockSensitivityAt (findOneRel n).dom f x :=
  Iff.rfl

end Papers.lipics_ccc_2026_39

end
