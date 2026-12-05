module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-Pin Hsu, "Sarymsakov-Type Semigroups
   With Support Dominance and Nested Mixing Cores", arXiv:2609.05050,
   https://arxiv.org/abs/2609.05050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.LinearAlgebra.Matrix.ConsensusSeminorm
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan

/-!
# Definitions for Sarymsakov-Type Semigroups With Support Dominance and Nested Mixing Cores

Core definitions and basic API for `arXiv:2609.05050` (Shun-Pin Hsu, *Sarymsakov-Type Semigroups
With Support Dominance and Nested Mixing Cores*), built on canonical carriers
`Matrix.rowStochastic`, `Matrix.spanSeminorm`, `Matrix.dobrushinCoeff`, and
`Matrix.constColMatrix`:

* Section II (`Preliminaries`): `IsNonneg`, `IsRowAllowable`, `consequentSet` ($F_A(I)$),
  `matrixSupport` ($\mathrm{supp}(A)$), `SupportDominates` ($A \succeq B$), `IsScrambling`,
  `IsGE`, `IsGR`, `SarymsakovClass` ($\mathcal{T}_0$), `ScramblingStochasticClass`
  ($\mathcal{S}_{\mathrm{scr}}$), `IsProbabilityVec`, `IsSIA`, `IsClosedStateSet`,
  `IsTerminalClass`, `backwardProd`, `stateTrajectory`, `IsMatrixSemigroup`, `IsConsensusSet`,
  `prodSet` ($\mathcal{C}^h$), `scramblingHorizon` ($h_{\mathrm{scr}}(\mathcal{C})$),
  `compactContractionCoeff` ($\theta_{\mathcal{P}, h}$), and `rowNormalizeMatrix`.
* Section III (`A Power-Generated Support Upper Hull`): `principalSupportUpper` ($\uparrow A$),
  `supportUpperHull` ($\uparrow \mathcal{G}$), `nonSarymsakovPowers` ($K(R)$),
  `equalPatternClass` ($\mathcal{E}(R)$), and `powerSupportUpperHull` ($\mathcal{U}(R)$).
* Section IV (`A Fixed-Core Block Semigroup`): `leadingBlock` ($P_{11}$ / $P^{[r]}$),
  `upperRightBlock` ($P_{12}$ / $P_{12}^{[r]}$), `lowerLeftBlock` ($P_{21}$ / $P_{21}^{[r]}$),
  `lowerRightBlock` ($P_{22}$ / $P_{22}^{[r]}$), `fixedCoreBlockClass`
  ($\mathcal{T}_{\mathrm{B}}(r)$), and `fixedCoreHorizon` ($h_{n,r} = \min\{r, n-1\}$).
* Section V (`Nested Expansion Compatibility and Almost Sarymsakov Matrices`):
  `nestedExpansionClassAt` ($\mathcal{T}_{\mathrm{NE}}(r)$), `nestedExpansionClass`
  ($\mathcal{T}_{\mathrm{NE}}$), `nestedExpansionLevel` ($\mathrm{lev}_{\mathrm{NE}}(P)$),
  `almostSarymsakovClassAt` ($\mathcal{T}_{\mathrm{AS}}(r)$), `almostSarymsakovClass`
  ($\mathcal{T}_{\mathrm{AS}}$), `almostSarymsakovLevel` ($\mathrm{lev}_{\mathrm{AS}}(P)$),
  `almostSarymsakovTruncated` ($\mathcal{T}_{\mathrm{AS}}^{[m]}$), and `universalHorizonBound`
  ($L_n = (n-1)(n-1)!$).
-/

@[expose] public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### Section II: Support-Based Preliminaries -/

/-- A real matrix `A` is entrywise nonnegative (`A ≥ 0`). -/
def IsNonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Definitional equation for `IsNonneg`. -/
theorem isNonneg_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsNonneg A = (∀ i j, 0 ≤ A i j) := by rfl

/-- Entrywise characterization of `IsNonneg`. -/
@[simp]
theorem isNonneg_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsNonneg A ↔ ∀ i j, 0 ≤ A i j := by rfl

/-- A nonnegative matrix `A` is row-allowable if every row has at least one strictly positive
entry (Section II, p. 1). -/
def IsRowAllowable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsNonneg A ∧ ∀ i : Fin m, ∃ j : Fin n, 0 < A i j

/-- Definitional equation for `IsRowAllowable`. -/
theorem isRowAllowable_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRowAllowable A = (IsNonneg A ∧ ∀ i : Fin m, ∃ j : Fin n, 0 < A i j) := by rfl

/-- Equivalence characterization of `IsRowAllowable`. -/
@[simp]
theorem isRowAllowable_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsRowAllowable A ↔ IsNonneg A ∧ ∀ i : Fin m, ∃ j : Fin n, 0 < A i j := by rfl

/-- The consequent set $F_A(I) = \{j \in \mathcal{N} : a_{ij} > 0 \text{ for some } i \in I\}$
of a row-index subset $I$ under $A$ (Equation (2)). -/
noncomputable def consequentSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ I, 0 < A i j

/-- Definitional equation for `consequentSet`. -/
theorem consequentSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    consequentSet A I = by
      classical
      exact Finset.univ.filter fun j ↦ ∃ i ∈ I, 0 < A i j := by rfl

/-- Membership in `consequentSet A I`. -/
@[simp]
theorem mem_consequentSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin m)} {j : Fin n} :
    j ∈ consequentSet A I ↔ ∃ i ∈ I, 0 < A i j := by
  classical
  simp [consequentSet_def]

/-- The positive support $\mathrm{supp}(A) = \{(i, j) : A_{ij} > 0\}$ of a matrix $A$. -/
def matrixSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m × Fin n) :=
  {p | 0 < A p.1 p.2}

/-- Definitional equation for `matrixSupport`. -/
theorem matrixSupport_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixSupport A = {p | 0 < A p.1 p.2} := by rfl

/-- Membership in `matrixSupport A`. -/
@[simp]
theorem mem_matrixSupport_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : Fin m × Fin n} :
    p ∈ matrixSupport A ↔ 0 < A p.1 p.2 := by rfl

/-- Support dominance $A \succeq B$, defined by $\mathrm{supp}(B) \subseteq
\mathrm{supp}(A)$ (Section II, p. 2). -/
def SupportDominates {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  matrixSupport B ⊆ matrixSupport A

/-- Definitional equation for `SupportDominates`. -/
theorem supportDominates_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    SupportDominates A B = (matrixSupport B ⊆ matrixSupport A) := by rfl

/-- Entrywise characterization of `SupportDominates A B`. -/
@[simp]
theorem supportDominates_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} :
    SupportDominates A B ↔ ∀ i j, 0 < B i j → 0 < A i j := by
  simp [supportDominates_def, Set.subset_def]

/-- A row-allowable square nonnegative matrix $A$ is scrambling if every pair of rows shares a
common positive column (Section II, p. 2). -/
def IsScrambling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRowAllowable A ∧ ∀ i j : Fin n, ∃ k : Fin n, 0 < A i k ∧ 0 < A j k

/-- Definitional equation for `IsScrambling`. -/
theorem isScrambling_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsScrambling A =
      (IsRowAllowable A ∧ ∀ i j : Fin n, ∃ k : Fin n, 0 < A i k ∧ 0 < A j k) := by rfl

/-- Equivalence characterization of `IsScrambling`. -/
@[simp]
theorem isScrambling_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsScrambling A ↔
      IsRowAllowable A ∧ ∀ i j : Fin n, ∃ k : Fin n, 0 < A i k ∧ 0 < A j k := by rfl

/-- A row-allowable square nonnegative matrix $A$ has the general expansion (`GE`) property if for
every pair of disjoint nonempty subsets $I, J \subseteq \mathcal{N}$ with disjoint consequent sets,
$|F_A(I) \cup F_A(J)| \ge |I \cup J|$ (Equation (4)). -/
def IsGE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRowAllowable A ∧
    ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
      Disjoint (consequentSet A I) (consequentSet A J) →
      (I ∪ J).card ≤ (consequentSet A I ∪ consequentSet A J).card

/-- Definitional equation for `IsGE`. -/
theorem isGE_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGE A =
      (IsRowAllowable A ∧
        ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
          Disjoint (consequentSet A I) (consequentSet A J) →
          (I ∪ J).card ≤ (consequentSet A I ∪ consequentSet A J).card) := by rfl

/-- Equivalence characterization of `IsGE`. -/
theorem isGE_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsGE A ↔
      IsRowAllowable A ∧
        ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
          Disjoint (consequentSet A I) (consequentSet A J) →
          (I ∪ J).card ≤ (consequentSet A I ∪ consequentSet A J).card := by rfl

/-- A row-allowable square nonnegative matrix $A$ has the strict expansion (`GR`) property if for
every pair of disjoint nonempty subsets $I, J \subseteq \mathcal{N}$ with disjoint consequent sets,
$|F_A(I) \cup F_A(J)| > |I \cup J|$ (Section II, p. 2). -/
def IsGR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRowAllowable A ∧
    ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
      Disjoint (consequentSet A I) (consequentSet A J) →
      (I ∪ J).card < (consequentSet A I ∪ consequentSet A J).card

/-- Definitional equation for `IsGR`. -/
theorem isGR_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGR A =
      (IsRowAllowable A ∧
        ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
          Disjoint (consequentSet A I) (consequentSet A J) →
          (I ∪ J).card < (consequentSet A I ∪ consequentSet A J).card) := by rfl

/-- Equivalence characterization of `IsGR`. -/
theorem isGR_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsGR A ↔
      IsRowAllowable A ∧
        ∀ I J : Finset (Fin n), Disjoint I J → I.Nonempty → J.Nonempty →
          Disjoint (consequentSet A I) (consequentSet A J) →
          (I ∪ J).card < (consequentSet A I ∪ consequentSet A J).card := by rfl

/-- The classical Sarymsakov class $\mathcal{T}_0$ of row-stochastic matrices with the `GR`
property (Section II, p. 2). -/
def SarymsakovClass (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ rowStochastic ℝ (Fin n) ∧ IsGR P}

/-- Definitional equation for `SarymsakovClass`. -/
theorem sarymsakovClass_def (n : ℕ) :
    SarymsakovClass n = {P | P ∈ rowStochastic ℝ (Fin n) ∧ IsGR P} := by rfl

/-- Membership in `SarymsakovClass n`. -/
@[simp]
theorem mem_sarymsakovClass_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ SarymsakovClass n ↔ P ∈ rowStochastic ℝ (Fin n) ∧ IsGR P := by rfl

/-- The class $\mathcal{S}_{\mathrm{scr}}$ of scrambling row-stochastic matrices of order $n$
(Section II, p. 2). -/
def ScramblingStochasticClass (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ rowStochastic ℝ (Fin n) ∧ IsScrambling P}

/-- Definitional equation for `ScramblingStochasticClass`. -/
theorem scramblingStochasticClass_def (n : ℕ) :
    ScramblingStochasticClass n = {P | P ∈ rowStochastic ℝ (Fin n) ∧ IsScrambling P} := by rfl

/-- Membership in `ScramblingStochasticClass n`. -/
@[simp]
theorem mem_scramblingStochasticClass_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ ScramblingStochasticClass n ↔ P ∈ rowStochastic ℝ (Fin n) ∧ IsScrambling P := by rfl

/-- A vector $v \in \mathbb{R}^n$ is a probability vector if its entries are nonnegative and sum
to $1$. -/
def IsProbabilityVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

/-- Definitional equation for `IsProbabilityVec`. -/
theorem isProbabilityVec_def {n : ℕ} (v : Fin n → ℝ) :
    IsProbabilityVec v = ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) := by rfl

/-- Equivalence characterization of `IsProbabilityVec`. -/
@[simp]
theorem isProbabilityVec_iff {n : ℕ} {v : Fin n → ℝ} :
    IsProbabilityVec v ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := by rfl

/-- A stochastic matrix $P \in \mathcal{S}_n$ is SIA (stochastic, indecomposable, and aperiodic) if
$P^k \to \mathbf{1} v^{\mathsf{T}}$ as $k \to \infty$ for some probability vector $v$
(Section II, p. 2). -/
def IsSIA {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P ∈ rowStochastic ℝ (Fin n) ∧
    ∃ v : Fin n → ℝ, IsProbabilityVec v ∧
      Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (constColMatrix v))

/-- Definitional equation for `IsSIA`. -/
theorem isSIA_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsSIA P =
      (P ∈ rowStochastic ℝ (Fin n) ∧
        ∃ v : Fin n → ℝ, IsProbabilityVec v ∧
          Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (constColMatrix v))) := by rfl

/-- Equivalence characterization of `IsSIA`. -/
theorem isSIA_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsSIA P ↔
      P ∈ rowStochastic ℝ (Fin n) ∧
        ∃ v : Fin n → ℝ, IsProbabilityVec v ∧
          Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (constColMatrix v)) := by rfl

/-- A nonempty subset $C \subseteq \mathcal{N}$ of states is closed under $A$ if
$F_A(C) \subseteq C$. -/
def IsClosedStateSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) : Prop :=
  C.Nonempty ∧ consequentSet A C ⊆ C

/-- Definitional equation for `IsClosedStateSet`. -/
theorem isClosedStateSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) :
    IsClosedStateSet A C = (C.Nonempty ∧ consequentSet A C ⊆ C) := by rfl

/-- Equivalence characterization of `IsClosedStateSet`. -/
@[simp]
theorem isClosedStateSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Finset (Fin n)} :
    IsClosedStateSet A C ↔ C.Nonempty ∧ consequentSet A C ⊆ C := by rfl

/-- A subset $C \subseteq \mathcal{N}$ is a terminal class of the directed graph of $A$ if it is a
minimal nonempty $A$-closed state set (Section IV, Proof of Lemma 5 and Examples 3–4). -/
def IsTerminalClass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) : Prop :=
  IsClosedStateSet A C ∧ ∀ C' : Finset (Fin n), C' ⊂ C → ¬IsClosedStateSet A C'

/-- Definitional equation for `IsTerminalClass`. -/
theorem isTerminalClass_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) :
    IsTerminalClass A C =
      (IsClosedStateSet A C ∧ ∀ C' : Finset (Fin n), C' ⊂ C → ¬IsClosedStateSet A C') := by rfl

/-- Equivalence characterization of `IsTerminalClass`. -/
theorem isTerminalClass_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Finset (Fin n)} :
    IsTerminalClass A C ↔
      IsClosedStateSet A C ∧ ∀ C' : Finset (Fin n), C' ⊂ C → ¬IsClosedStateSet A C' := by rfl

/-- Backward matrix product $P(k-1) \cdots P(0)$ governing the discrete-time switched system
$x(k+1) = P(k) x(k)$ (Section I, Equation (1)). -/
def backwardProd {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => P k * backwardProd P k

/-- At $k = 0$, `backwardProd P 0` is the identity matrix. -/
@[simp]
theorem backwardProd_zero {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    backwardProd P 0 = 1 := by rfl

/-- Step recurrence `backwardProd P (k + 1) = P k * backwardProd P k`. -/
@[simp]
theorem backwardProd_succ {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    backwardProd P (k + 1) = P k * backwardProd P k := by rfl

/-- State trajectory $x(k) = P(k-1) \cdots P(0) x(0)$ of the switched consensus system
$x(k+1) = P(k) x(k)$ (Equation (1)). -/
def stateTrajectory {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  backwardProd P k *ᵥ x₀

/-- Definitional equation for `stateTrajectory`. -/
theorem stateTrajectory_def {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    stateTrajectory P x₀ k = backwardProd P k *ᵥ x₀ := by rfl

/-- Initial state `stateTrajectory P x₀ 0 = x₀`. -/
@[simp]
theorem stateTrajectory_zero {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    stateTrajectory P x₀ 0 = x₀ := by
  simp [stateTrajectory_def]

/-- Evolution equation $x(k+1) = P(k) x(k)$ (Equation (1)). -/
@[simp]
theorem stateTrajectory_succ {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    stateTrajectory P x₀ (k + 1) = P k *ᵥ stateTrajectory P x₀ k := by
  simp [stateTrajectory_def, mulVec_mulVec]

/-- A class $\mathcal{C}$ of $n \times n$ matrices is a semigroup if it is closed under matrix
multiplication. -/
def IsMatrixSemigroup {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ ⦃P Q : Matrix (Fin n) (Fin n) ℝ⦄, P ∈ C → Q ∈ C → P * Q ∈ C

/-- Definitional equation for `IsMatrixSemigroup`. -/
theorem isMatrixSemigroup_def {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsMatrixSemigroup C =
      (∀ ⦃P Q : Matrix (Fin n) (Fin n) ℝ⦄, P ∈ C → Q ∈ C → P * Q ∈ C) := by rfl

/-- Equivalence characterization of `IsMatrixSemigroup`. -/
@[simp]
theorem isMatrixSemigroup_iff {n : ℕ} {C : Set (Matrix (Fin n) (Fin n) ℝ)} :
    IsMatrixSemigroup C ↔
      ∀ ⦃P Q : Matrix (Fin n) (Fin n) ℝ⦄, P ∈ C → Q ∈ C → P * Q ∈ C := by rfl

/-- A family $\mathcal{P} \subseteq \mathcal{S}_n$ is a consensus set if for every switching
sequence $P(k) \in \mathcal{P}$ and every initial state $x_0 \in \mathbb{R}^n$, the state
trajectory $x(k)$ converges to $c \mathbf{1}$ for some scalar $c \in \mathbb{R}$ (Section I, p. 1).
-/
def IsConsensusSet {n : ℕ} (PSet : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  PSet ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∧
    ∀ P : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ k, P k ∈ PSet) →
      ∀ x₀ : Fin n → ℝ, ∃ c : ℝ,
        Tendsto (fun k : ℕ ↦ stateTrajectory P x₀ k) atTop (𝓝 (Function.const (Fin n) c))

/-- Definitional equation for `IsConsensusSet`. -/
theorem isConsensusSet_def {n : ℕ} (PSet : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsConsensusSet PSet =
      (PSet ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∧
        ∀ P : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ k, P k ∈ PSet) →
          ∀ x₀ : Fin n → ℝ, ∃ c : ℝ,
            Tendsto (fun k : ℕ ↦ stateTrajectory P x₀ k) atTop
              (𝓝 (Function.const (Fin n) c))) := by rfl

/-- Equivalence characterization of `IsConsensusSet`. -/
theorem isConsensusSet_iff {n : ℕ} {PSet : Set (Matrix (Fin n) (Fin n) ℝ)} :
    IsConsensusSet PSet ↔
      PSet ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∧
        ∀ P : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ k, P k ∈ PSet) →
          ∀ x₀ : Fin n → ℝ, ∃ c : ℝ,
            Tendsto (fun k : ℕ ↦ stateTrajectory P x₀ k) atTop
              (𝓝 (Function.const (Fin n) c)) := by rfl

/-- The set $\mathcal{C}^h$ of all $h$-factor matrix products from $\mathcal{C}$
(Section II, p. 2). -/
def prodSet {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) (h : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ L : List (Matrix (Fin n) (Fin n) ℝ), L.length = h ∧ (∀ P ∈ L, P ∈ C) ∧ L.prod = M}

/-- Definitional equation for `prodSet`. -/
theorem prodSet_def {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) (h : ℕ) :
    prodSet C h =
      {M | ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length = h ∧ (∀ P ∈ L, P ∈ C) ∧ L.prod = M} := by rfl

/-- Membership in `prodSet C h`. -/
@[simp]
theorem mem_prodSet_iff {n : ℕ} {C : Set (Matrix (Fin n) (Fin n) ℝ)} {h : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ prodSet C h ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length = h ∧ (∀ P ∈ L, P ∈ C) ∧ L.prod = M := by rfl

/-- The uniform scrambling horizon
$h_{\mathrm{scr}}(\mathcal{C}) = \min\{h \ge 1 : \mathcal{C}^h \subseteq
\mathcal{S}_{\mathrm{scr}}\}$ (Equation (8)). -/
noncomputable def scramblingHorizon {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ prodSet C h ⊆ ScramblingStochasticClass n}

/-- Definitional equation for `scramblingHorizon`. -/
theorem scramblingHorizon_def {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) :
    scramblingHorizon C =
      sInf {h : ℕ | 1 ≤ h ∧ prodSet C h ⊆ ScramblingStochasticClass n} := by rfl

/-- The $h$-block worst-case Dobrushin contraction coefficient
$\theta_{\mathcal{P}, h} = \sup_{P_1, \ldots, P_h \in \mathcal{P}} \delta(P_h \cdots P_1)$
(Lemma 4, Equation (9)). -/
noncomputable def compactContractionCoeff {n : ℕ} [NeZero n]
    (PSet : Set (Matrix (Fin n) (Fin n) ℝ)) (h : ℕ) : ℝ :=
  sSup (dobrushinCoeff '' prodSet PSet h)

/-- Definitional equation for `compactContractionCoeff`. -/
theorem compactContractionCoeff_def {n : ℕ} [NeZero n]
    (PSet : Set (Matrix (Fin n) (Fin n) ℝ)) (h : ℕ) :
    compactContractionCoeff PSet h = sSup (dobrushinCoeff '' prodSet PSet h) := by rfl

/-- Row normalization $\widehat{A} = \mathrm{diag}(A \mathbf{1})^{-1} A$ of a square matrix
$A$ (Remark 1 and Proof of Lemma 3). -/
noncomputable def rowNormalizeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k : Fin n, A i k

/-- Definitional equation for `rowNormalizeMatrix`. -/
theorem rowNormalizeMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rowNormalizeMatrix A = Matrix.of fun i j ↦ A i j / ∑ k : Fin n, A i k := by rfl

/-- Entrywise evaluation of `rowNormalizeMatrix`. -/
@[simp]
theorem rowNormalizeMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowNormalizeMatrix A i j = A i j / ∑ k : Fin n, A i k := by rfl

/-! ### Section III: A Power-Generated Support Upper Hull -/

/-- The principal support upper set
$\uparrow A = \{P \in \mathcal{S}_n : \mathrm{supp}(A) \subseteq \mathrm{supp}(P)\}$
(Equation (11)). -/
def principalSupportUpper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ rowStochastic ℝ (Fin n) ∧ SupportDominates P A}

/-- Definitional equation for `principalSupportUpper`. -/
theorem principalSupportUpper_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    principalSupportUpper A = {P | P ∈ rowStochastic ℝ (Fin n) ∧ SupportDominates P A} := by rfl

/-- Membership in `principalSupportUpper A`. -/
@[simp]
theorem mem_principalSupportUpper_iff {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ principalSupportUpper A ↔ P ∈ rowStochastic ℝ (Fin n) ∧ SupportDominates P A := by rfl

/-- The support upper hull $\uparrow \mathcal{G} = \bigcup_{A \in \mathcal{G}} \uparrow A$
(Equation (12)). -/
def supportUpperHull {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  ⋃ A ∈ G, principalSupportUpper A

/-- Definitional equation for `supportUpperHull`. -/
theorem supportUpperHull_def {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℝ)) :
    supportUpperHull G = ⋃ A ∈ G, principalSupportUpper A := by rfl

/-- Membership in `supportUpperHull G`. -/
@[simp]
theorem mem_supportUpperHull_iff {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℝ)}
    {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ supportUpperHull G ↔ ∃ A ∈ G, P ∈ principalSupportUpper A := by
  simp only [supportUpperHull_def, Set.mem_iUnion, exists_prop]

/-- The set $K(R) = \{k \ge 1 : R^k \notin \mathcal{T}_0\}$ of positive power exponents whose
powers are not Sarymsakov (Equation (13)). -/
def nonSarymsakovPowers {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ R ^ k ∉ SarymsakovClass n}

/-- Definitional equation for `nonSarymsakovPowers`. -/
theorem nonSarymsakovPowers_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    nonSarymsakovPowers R = {k : ℕ | 1 ≤ k ∧ R ^ k ∉ SarymsakovClass n} := by rfl

/-- Membership in `nonSarymsakovPowers R`. -/
@[simp]
theorem mem_nonSarymsakovPowers_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} :
    k ∈ nonSarymsakovPowers R ↔ 1 ≤ k ∧ R ^ k ∉ SarymsakovClass n := by rfl

/-- The equal-pattern baseline class
$\mathcal{E}(R) = \mathcal{T}_0 \cup \bigcup_{k \in K(R)} \{P \in \mathcal{S}_n :
\mathrm{supp}(P) = \mathrm{supp}(R^k)\}$ (Equation (14)). -/
def equalPatternClass {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  SarymsakovClass n ∪
    ⋃ k ∈ nonSarymsakovPowers R,
      {P | P ∈ rowStochastic ℝ (Fin n) ∧ matrixSupport P = matrixSupport (R ^ k)}

/-- Definitional equation for `equalPatternClass`. -/
theorem equalPatternClass_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    equalPatternClass R =
      (SarymsakovClass n ∪
        ⋃ k ∈ nonSarymsakovPowers R,
          {P | P ∈ rowStochastic ℝ (Fin n) ∧ matrixSupport P = matrixSupport (R ^ k)}) := by rfl

/-- Membership in `equalPatternClass R`. -/
theorem mem_equalPatternClass_iff {n : ℕ} {R P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ equalPatternClass R ↔
      P ∈ SarymsakovClass n ∨
        ∃ k ∈ nonSarymsakovPowers R,
          P ∈ rowStochastic ℝ (Fin n) ∧ matrixSupport P = matrixSupport (R ^ k) := by
  simp only [equalPatternClass_def, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred, exists_prop]

/-- The power-generated support upper hull
$\mathcal{U}(R) = \mathcal{T}_0 \cup \bigcup_{k \ge 1} \uparrow R^k$
(Equation (15)). -/
def powerSupportUpperHull {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  SarymsakovClass n ∪ ⋃ (k : ℕ) (_ : 1 ≤ k), principalSupportUpper (R ^ k)

/-- Definitional equation for `powerSupportUpperHull`. -/
theorem powerSupportUpperHull_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    powerSupportUpperHull R =
      (SarymsakovClass n ∪ ⋃ (k : ℕ) (_ : 1 ≤ k), principalSupportUpper (R ^ k)) := by rfl

/-- Membership in `powerSupportUpperHull R`. -/
theorem mem_powerSupportUpperHull_iff {n : ℕ} {R P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ powerSupportUpperHull R ↔
      P ∈ SarymsakovClass n ∨ ∃ k : ℕ, 1 ≤ k ∧ P ∈ principalSupportUpper (R ^ k) := by
  simp only [powerSupportUpperHull_def, Set.mem_union, Set.mem_iUnion, exists_prop]

/-! ### Section IV: A Fixed-Core Block Semigroup -/

/-- The leading principal $r \times r$ block $P_{11}$ (also denoted $P^{[r]}$ in Section V,
Equations (19) and (31)). -/
def leadingBlock {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩

/-- Definitional equation for `leadingBlock`. -/
theorem leadingBlock_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    leadingBlock P r hr =
      Matrix.of fun i j ↦
        P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by rfl

/-- Entrywise evaluation of `leadingBlock`. -/
@[simp]
theorem leadingBlock_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n)
    (i j : Fin r) :
    leadingBlock P r hr i j =
      P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by rfl

/-- The upper-right $r \times (n - r)$ block $P_{12}$ (also denoted $P_{12}^{[r]}$ in Section V,
Equations (19) and (31)). -/
def upperRightBlock {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin r) (Fin (n - r)) ℝ :=
  Matrix.of fun i j ↦ P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨r + j.1, by omega⟩

/-- Definitional equation for `upperRightBlock`. -/
theorem upperRightBlock_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    upperRightBlock P r hr =
      Matrix.of fun i j ↦ P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨r + j.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `upperRightBlock`. -/
@[simp]
theorem upperRightBlock_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    upperRightBlock P r hr i j =
      P ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨r + j.1, by omega⟩ := by rfl

/-- The lower-left $(n - r) \times r$ block $P_{21}$ (also denoted $P_{21}^{[r]}$ in Section V,
Equations (19) and (31)). -/
def lowerLeftBlock {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin (n - r)) (Fin r) ℝ :=
  Matrix.of fun i j ↦ P ⟨r + i.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩

/-- Definitional equation for `lowerLeftBlock`. -/
theorem lowerLeftBlock_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    lowerLeftBlock P r hr =
      Matrix.of fun i j ↦ P ⟨r + i.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by rfl

/-- Entrywise evaluation of `lowerLeftBlock`. -/
@[simp]
theorem lowerLeftBlock_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n)
    (i : Fin (n - r)) (j : Fin r) :
    lowerLeftBlock P r hr i j =
      P ⟨r + i.1, by omega⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by rfl

/-- The lower-right $(n - r) \times (n - r)$ block $P_{22}$ (also denoted $P_{22}^{[r]}$ in
Section V, Equations (19) and (31)). -/
def lowerRightBlock {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin (n - r)) (Fin (n - r)) ℝ :=
  Matrix.of fun i j ↦ P ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩

/-- Definitional equation for `lowerRightBlock`. -/
theorem lowerRightBlock_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    lowerRightBlock P r hr =
      Matrix.of fun i j ↦ P ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `lowerRightBlock`. -/
@[simp]
theorem lowerRightBlock_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n)
    (i j : Fin (n - r)) :
    lowerRightBlock P r hr i j = P ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by rfl

/-- The fixed-core block class $\mathcal{T}_{\mathrm{B}}(r)$ for $r \in \{1, \ldots, n\}$,
consisting of $P \in \mathcal{S}_n$ for which $P_{11}$ has the `GR` property and $P_{21}$ is
row-allowable ($\mathcal{T}_{\mathrm{B}}(n) = \mathcal{T}_0$; Definition 1, p. 3). -/
def fixedCoreBlockClass (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ rowStochastic ℝ (Fin n) ∧
    ∃ hr : 1 ≤ r ∧ r ≤ n,
      IsGR (leadingBlock P r hr.2) ∧ IsRowAllowable (lowerLeftBlock P r hr.2)}

/-- Definitional equation for `fixedCoreBlockClass`. -/
theorem fixedCoreBlockClass_def (n r : ℕ) :
    fixedCoreBlockClass n r =
      {P | P ∈ rowStochastic ℝ (Fin n) ∧
        ∃ hr : 1 ≤ r ∧ r ≤ n,
          IsGR (leadingBlock P r hr.2) ∧ IsRowAllowable (lowerLeftBlock P r hr.2)} := by rfl

/-- Membership in `fixedCoreBlockClass n r` when $1 \le r \le n$. -/
@[simp]
theorem mem_fixedCoreBlockClass_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ fixedCoreBlockClass n r ↔
      P ∈ rowStochastic ℝ (Fin n) ∧
        IsGR (leadingBlock P r hrn) ∧ IsRowAllowable (lowerLeftBlock P r hrn) := by
  simp [fixedCoreBlockClass_def, hr1, hrn]

/-- The exact fixed-core scrambling horizon $h_{n, r} = \min\{r, n - 1\}$
(Theorem 3, Equation (22)). -/
def fixedCoreHorizon (n r : ℕ) : ℕ :=
  min r (n - 1)

/-- Definitional equation for `fixedCoreHorizon`. -/
theorem fixedCoreHorizon_def (n r : ℕ) :
    fixedCoreHorizon n r = min r (n - 1) := by rfl

/-- Evaluation of `fixedCoreHorizon`. -/
@[simp]
theorem fixedCoreHorizon_apply (n r : ℕ) :
    fixedCoreHorizon n r = min r (n - 1) := by rfl

/-! ### Section V: Nested Expansion Compatibility and Almost Sarymsakov Matrices -/

/-- The nested-expansion class $\mathcal{T}_{\mathrm{NE}}(r)$ at level $r \in \{1, \ldots, n\}$,
consisting of $P \in \mathcal{S}_n$ for which $P^{[r]}$ is `GR` and $P^{[s]}$ is `GE` for every
$s \in \{r + 1, \ldots, n\}$ (Definition 2). -/
def nestedExpansionClassAt (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ rowStochastic ℝ (Fin n) ∧
    ∃ hr : 1 ≤ r ∧ r ≤ n,
      IsGR (leadingBlock P r hr.2) ∧
        ∀ (s : ℕ) (hs : r < s ∧ s ≤ n), IsGE (leadingBlock P s hs.2)}

/-- Definitional equation for `nestedExpansionClassAt`. -/
theorem nestedExpansionClassAt_def (n r : ℕ) :
    nestedExpansionClassAt n r =
      {P | P ∈ rowStochastic ℝ (Fin n) ∧
        ∃ hr : 1 ≤ r ∧ r ≤ n,
          IsGR (leadingBlock P r hr.2) ∧
            ∀ (s : ℕ) (hs : r < s ∧ s ≤ n), IsGE (leadingBlock P s hs.2)} := by rfl

/-- Membership in `nestedExpansionClassAt n r` when $1 \le r \le n$. -/
@[simp]
theorem mem_nestedExpansionClassAt_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ nestedExpansionClassAt n r ↔
      P ∈ rowStochastic ℝ (Fin n) ∧
        IsGR (leadingBlock P r hrn) ∧
          ∀ (s : ℕ) (hs : r < s ∧ s ≤ n), IsGE (leadingBlock P s hs.2) := by
  simp [nestedExpansionClassAt_def, hr1, hrn]

/-- The full nested-expansion class $\mathcal{T}_{\mathrm{NE}} = \bigcup_{r=1}^n
\mathcal{T}_{\mathrm{NE}}(r)$ (Definition 2, Equation (32)). -/
def nestedExpansionClass (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  ⋃ r ∈ Finset.Icc 1 n, nestedExpansionClassAt n r

/-- Definitional equation for `nestedExpansionClass`. -/
theorem nestedExpansionClass_def (n : ℕ) :
    nestedExpansionClass n = ⋃ r ∈ Finset.Icc 1 n, nestedExpansionClassAt n r := by rfl

/-- Membership in `nestedExpansionClass n`. -/
@[simp]
theorem mem_nestedExpansionClass_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ nestedExpansionClass n ↔
      ∃ r : ℕ, (1 ≤ r ∧ r ≤ n) ∧ P ∈ nestedExpansionClassAt n r := by
  simp [nestedExpansionClass_def]

/-- The nested-expansion level $\mathrm{lev}_{\mathrm{NE}}(P) =
\min\{r : P \in \mathcal{T}_{\mathrm{NE}}(r)\}$ (Definition 2, Equation (32)). -/
noncomputable def nestedExpansionLevel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf {r : ℕ | P ∈ nestedExpansionClassAt n r}

/-- Definitional equation for `nestedExpansionLevel`. -/
theorem nestedExpansionLevel_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    nestedExpansionLevel P = sInf {r : ℕ | P ∈ nestedExpansionClassAt n r} := by rfl

/-- The almost Sarymsakov class $\mathcal{T}_{\mathrm{AS}}(r)$ at level $r \in \{1, \ldots, n\}$,
defined by $\{P \in \mathcal{T}_{\mathrm{NE}}(r) : P_{21}^{[r]} \text{ is row-allowable}\}$
(Definition 3, Equation (35)). -/
def almostSarymsakovClassAt (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ nestedExpansionClassAt n r ∧
    ∃ hr : 1 ≤ r ∧ r ≤ n, IsRowAllowable (lowerLeftBlock P r hr.2)}

/-- Definitional equation for `almostSarymsakovClassAt`. -/
theorem almostSarymsakovClassAt_def (n r : ℕ) :
    almostSarymsakovClassAt n r =
      {P | P ∈ nestedExpansionClassAt n r ∧
        ∃ hr : 1 ≤ r ∧ r ≤ n, IsRowAllowable (lowerLeftBlock P r hr.2)} := by rfl

/-- Membership in `almostSarymsakovClassAt n r` when $1 \le r \le n$. -/
@[simp]
theorem mem_almostSarymsakovClassAt_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ almostSarymsakovClassAt n r ↔
      P ∈ nestedExpansionClassAt n r ∧ IsRowAllowable (lowerLeftBlock P r hrn) := by
  simp [almostSarymsakovClassAt_def, hr1, hrn]

/-- The almost Sarymsakov class $\mathcal{T}_{\mathrm{AS}} = \bigcup_{r=1}^n
\mathcal{T}_{\mathrm{AS}}(r)$ (Definition 3, Equation (36)). -/
def almostSarymsakovClass (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  ⋃ r ∈ Finset.Icc 1 n, almostSarymsakovClassAt n r

/-- Definitional equation for `almostSarymsakovClass`. -/
theorem almostSarymsakovClass_def (n : ℕ) :
    almostSarymsakovClass n = ⋃ r ∈ Finset.Icc 1 n, almostSarymsakovClassAt n r := by rfl

/-- Membership in `almostSarymsakovClass n`. -/
@[simp]
theorem mem_almostSarymsakovClass_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ almostSarymsakovClass n ↔
      ∃ r : ℕ, (1 ≤ r ∧ r ≤ n) ∧ P ∈ almostSarymsakovClassAt n r := by
  simp [almostSarymsakovClass_def]

/-- The almost Sarymsakov level $\mathrm{lev}_{\mathrm{AS}}(P) =
\min\{r : P \in \mathcal{T}_{\mathrm{AS}}(r)\}$ (Definition 3, Equation (36)). -/
noncomputable def almostSarymsakovLevel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf {r : ℕ | P ∈ almostSarymsakovClassAt n r}

/-- Definitional equation for `almostSarymsakovLevel`. -/
theorem almostSarymsakovLevel_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    almostSarymsakovLevel P = sInf {r : ℕ | P ∈ almostSarymsakovClassAt n r} := by rfl

/-- The truncated almost Sarymsakov union $\mathcal{T}_{\mathrm{AS}}^{[m]} =
\bigcup_{r=1}^m \mathcal{T}_{\mathrm{AS}}(r)$ (Theorem 5). -/
def almostSarymsakovTruncated (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  ⋃ r ∈ Finset.Icc 1 m, almostSarymsakovClassAt n r

/-- Definitional equation for `almostSarymsakovTruncated`. -/
theorem almostSarymsakovTruncated_def (n m : ℕ) :
    almostSarymsakovTruncated n m = ⋃ r ∈ Finset.Icc 1 m, almostSarymsakovClassAt n r := by rfl

/-- Membership in `almostSarymsakovTruncated n m`. -/
@[simp]
theorem mem_almostSarymsakovTruncated_iff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ almostSarymsakovTruncated n m ↔
      ∃ r : ℕ, (1 ≤ r ∧ r ≤ m) ∧ P ∈ almostSarymsakovClassAt n r := by
  simp [almostSarymsakovTruncated_def]

/-- The dimension-only universal scrambling-horizon upper bound
$L_n = (n - 1)(n - 1)!$ for almost Sarymsakov matrices of order $n$
(Theorem 5, Equation (42)). -/
def universalHorizonBound (n : ℕ) : ℕ :=
  (n - 1) * Nat.factorial (n - 1)

/-- Definitional equation for `universalHorizonBound`. -/
theorem universalHorizonBound_def (n : ℕ) :
    universalHorizonBound n = (n - 1) * Nat.factorial (n - 1) := by rfl

/-- Evaluation of `universalHorizonBound`. -/
@[simp]
theorem universalHorizonBound_apply (n : ℕ) :
    universalHorizonBound n = (n - 1) * Nat.factorial (n - 1) := by rfl

end Papers.arxiv_2609_05050
