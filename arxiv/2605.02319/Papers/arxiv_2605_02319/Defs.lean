module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Differential Privacy Channels, Blackwell Order, and Statistical Decision Risks

Foundational carriers, channel constructions, local differential privacy (LDP) definitions,
Blackwell dominance and maximality, group symmetry actions, risk-functional properties, and
Bayesian/minimax statistical decision-making risks for `arXiv:2605.02319v2`.

## Main declarations

- `Papers.«arxiv-2605.02319».IsChannelMatrix`, `Papers.«arxiv-2605.02319».FiniteChannel`:
  column-stochastic channel matrices and finite-output channels $\mathcal{P}(\mathcal{X} \to *)$,
  with identity, relabeling, direct-sum, zero-padding, and convex-combination constructors, plus
  bridges to `Matrix.colStochastic` and `InformationTheory.IsDiscreteMarkovKernel`.
- `Papers.«arxiv-2605.02319».IsEpsLDPMatrix`, `Papers.«arxiv-2605.02319».FiniteChannel.IsEpsLDP`,
  `Papers.«arxiv-2605.02319».epsLDPChannels`: $\varepsilon$-local differential privacy and bridge
  to `InformationTheory.IsPureDP`.
- `Papers.«arxiv-2605.02319».BlackwellDom`, `Papers.«arxiv-2605.02319».BlackwellEquiv`,
  `Papers.«arxiv-2605.02319».IsMaximalIn`, `Papers.«arxiv-2605.02319».maxChannels`,
  `Papers.«arxiv-2605.02319».maxLDPChannels`: Blackwell post-processing preorder, equivalence
  setoid, maximal channels, and bridge to `ProbabilityTheory.IsBlackwellSufficient`.
- `Papers.«arxiv-2605.02319».GroupActionOn`, `Papers.«arxiv-2605.02319».actMatrix`,
  `Papers.«arxiv-2605.02319».FiniteChannel.act`, `Papers.«arxiv-2605.02319».gInvLDPChannels`,
  `Papers.«arxiv-2605.02319».gInvMaxLDPChannels`: group actions and $G$-invariant LDP channels.
- `Papers.«arxiv-2605.02319».SatisfiesDPI`, `Papers.«arxiv-2605.02319».SatisfiesDSQCVX`,
  `Papers.«arxiv-2605.02319».SatisfiesDSA`, `Papers.«arxiv-2605.02319».SatisfiesCCV`,
  `Papers.«arxiv-2605.02319».IsGInvariantMap`: functional properties of channel risk maps.
- `Papers.«arxiv-2605.02319».DecisionScenario`, `Papers.«arxiv-2605.02319».DecisionRule`:
  statistical decision-making scenarios, randomized decision rules, Bayesian and minimax risks,
  optimal privacy-utility trade-offs (`putBayes`, `putMinimax`), post-processing and group-action
  risk identities, weak minimax duality, and the equalizer rule.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`):

- Section II-A (`\label{sec:notations}`): `IsChannelMatrix`, `FiniteChannel`,
  `FiniteChannel.ofMatrix`, `FiniteChannel.ofAnyOut`, `FiniteChannel.idChannel`,
  `FiniteChannel.relabel`, `FiniteChannel.directSum`, `FiniteChannel.directSumTwo`,
  `FiniteChannel.zeroPad`, `FiniteChannel.convexComb`, `GroupActionOn`.
- Section II-C (`\label{sec:stat_dec}`, Def. 4): `IsEpsLDPMatrix`, `FiniteChannel.IsEpsLDP`,
  `epsLDPChannels`, `DecisionScenario`, `DecisionRule`, `DecisionScenario.risk`,
  `DecisionScenario.bayesRiskOfRule`, `DecisionScenario.worstCaseRisk`,
  `DecisionScenario.optBayesRisk`, `DecisionScenario.optMinimaxRisk`, `DecisionScenario.putBayes`,
  `DecisionScenario.putMinimax`, `DecisionScenario.IsOptimalBayesLDPChannel`,
  `DecisionScenario.IsOptimalMinimaxLDPChannel`.
- Definition 5 (`\label{def:g_invariant_problem}`) and Definition 6 (`\label{def:invariant_ch}`):
  `DecisionScenario.IsGInvariant`, `IsGInvariantPrior`, `actMatrix`, `FiniteChannel.act`,
  `FiniteChannel.IsGInvariantWRT`, `FiniteChannel.IsGInvariant`, `gInvLDPChannels`,
  `gInvMaxLDPChannels`.
- Section III-A (`\label{sec:struct}`), Definitions 7–9 (`\label{def:struct}`), and Definition 10
  (`\label{def:invariant_utility}`): `BlackwellDom`, `BlackwellEquiv`, `blackwellSetoid`,
  `IsMaximalIn`, `maxChannels`, `maxLDPChannels`, `SatisfiesDPI`, `SatisfiesDSQCVX`,
  `SatisfiesDSA`, `SatisfiesCCV`, `IsGInvariantMap`.
- Appendix A-A (`\label{sec:pf_BM_structure}`) and Section IV-A (`\label{sec:priv_HT}`, Equalizer
  Rule): `DecisionScenario.risk_compMatrix`, `DecisionScenario.risk_directSum`,
  `DecisionScenario.risk_actMatrix`, `DecisionScenario.optBayesRisk_le_optMinimaxRisk`,
  `DecisionScenario.putBayes_le_putMinimax`,
  `DecisionScenario.equalizer_optMinimaxRisk_eq_optBayesRisk`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

universe u

/-! ### 1. Channel matrices and finite-output channels -/

/-- A real matrix $Q \in \mathbb{R}^{Y \times X}$ with finite row type $Y$ is a channel matrix
(column-stochastic matrix) if all entries are nonnegative and each column sums to $1$. -/
def IsChannelMatrix {Y X : Type*} [Fintype Y] (Q : Matrix Y X ℝ) : Prop :=
  (∀ y x, 0 ≤ Q y x) ∧ ∀ x, ∑ y : Y, Q y x = 1
theorem isChannelMatrix_def {Y X : Type*} [Fintype Y] (Q : Matrix Y X ℝ) :
    IsChannelMatrix Q = ((∀ y x, 0 ≤ Q y x) ∧ ∀ x, ∑ y : Y, Q y x = 1) := by rfl
@[simp, grind =] theorem isChannelMatrix_iff {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ} :
    IsChannelMatrix Q ↔ (∀ y x, 0 ≤ Q y x) ∧ ∀ x, ∑ y : Y, Q y x = 1 := by rfl

/-- Every entry of a channel matrix is nonnegative. -/
theorem IsChannelMatrix.nonneg {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ}
    (hQ : IsChannelMatrix Q) (y : Y) (x : X) : 0 ≤ Q y x := (isChannelMatrix_iff.mp hQ).1 y x

/-- Every column of a channel matrix sums to $1$. -/
theorem IsChannelMatrix.col_sum {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ}
    (hQ : IsChannelMatrix Q) (x : X) : ∑ y : Y, Q y x = 1 := (isChannelMatrix_iff.mp hQ).2 x

/-- Every entry of a channel matrix is at most $1$. -/
theorem IsChannelMatrix.entry_le_one {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ}
    (hQ : IsChannelMatrix Q) (y : Y) (x : X) : Q y x ≤ 1 := by
  rw [← hQ.col_sum x]
  exact Finset.single_le_sum (fun y' _ ↦ hQ.nonneg y' x) (Finset.mem_univ y)

/-- The matrix product $W Q$ of two channel matrices is a channel matrix. -/
theorem IsChannelMatrix.mul {Z Y X : Type*} [Fintype Z] [Fintype Y]
    {W : Matrix Z Y ℝ} {Q : Matrix Y X ℝ}
    (hW : IsChannelMatrix W) (hQ : IsChannelMatrix Q) : IsChannelMatrix (W * Q) := by
  rw [isChannelMatrix_iff]
  refine ⟨fun z x ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hW.nonneg z y) (hQ.nonneg y x)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hW.col_sum, one_mul]
    exact hQ.col_sum x

/-- The identity matrix on a finite decidable type is a channel matrix. -/
theorem isChannelMatrix_one {X : Type*} [Fintype X] [DecidableEq X] :
    IsChannelMatrix (1 : Matrix X X ℝ) := by
  rw [isChannelMatrix_iff]
  refine ⟨fun y x ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : y = x <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

/-- Square real channel matrices coincide with elements of `Matrix.colStochastic ℝ X`. -/
theorem isChannelMatrix_iff_mem_colStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {Q : Matrix X X ℝ} : IsChannelMatrix Q ↔ Q ∈ Matrix.colStochastic ℝ X := by
  rw [isChannelMatrix_iff, Matrix.mem_colStochastic_iff_sum]

/-- Channel matrices $Q \in \mathbb{R}^{Y \times X}$ correspond under transposition of arguments to
discrete Markov kernels $x \mapsto Q(\cdot, x)$ in `InformationTheory.IsDiscreteMarkovKernel`. -/
theorem isChannelMatrix_iff_isDiscreteMarkovKernel {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ} :
    IsChannelMatrix Q ↔ InformationTheory.IsDiscreteMarkovKernel (fun x y ↦ Q y x) := by
  rw [isChannelMatrix_iff, InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one,
    forall_comm]

/-- Forward bridge from `IsChannelMatrix` to `InformationTheory.IsDiscreteMarkovKernel`. -/
theorem IsChannelMatrix.isDiscreteMarkovKernel {Y X : Type*} [Fintype Y] {Q : Matrix Y X ℝ}
    (hQ : IsChannelMatrix Q) : InformationTheory.IsDiscreteMarkovKernel (fun x y ↦ Q y x) :=
  isChannelMatrix_iff_isDiscreteMarkovKernel.mp hQ

/-- A finite-output channel $Q \in \mathcal{P}(X \to *)$ from input alphabet $X$ to an arbitrary
finite output alphabet `Out` in universe `u`, represented by a column-stochastic matrix. -/
structure FiniteChannel (X : Type u) : Type (u + 1) where
  /-- Output alphabet of the channel. -/
  Out : Type u
  /-- Finiteness instance on the output alphabet `Out`. -/
  [instFintypeOut : Fintype Out]
  /-- Transition probability matrix $Q \in \mathbb{R}^{\mathrm{Out} \times X}$. -/
  matrix : Matrix Out X ℝ
  /-- Nonnegativity of all transition probabilities. -/
  nonneg : ∀ y x, 0 ≤ matrix y x
  /-- Column-sum normalization $\sum_{y \in \mathrm{Out}} Q(y, x) = 1$ for every $x \in X$. -/
  col_sum : ∀ x, ∑ y : Out, matrix y x = 1

/-- Canonical `Fintype` instance on the output alphabet `Q.Out` of a `FiniteChannel`. -/
instance instFintypeFiniteChannelOut {X : Type u} (Q : FiniteChannel X) :
    Fintype Q.Out := Q.instFintypeOut

section ChannelConstructors
variable {X : Type u}

/-- The transition matrix of any `FiniteChannel` satisfies `IsChannelMatrix`. -/
theorem FiniteChannel.isChannelMatrix (Q : FiniteChannel X) : IsChannelMatrix Q.matrix :=
  isChannelMatrix_iff.mpr ⟨Q.nonneg, Q.col_sum⟩

/-- Every transition probability of a `FiniteChannel` is at most $1$. -/
theorem FiniteChannel.entry_le_one (Q : FiniteChannel X) (y : Q.Out) (x : X) : Q.matrix y x ≤ 1 :=
  Q.isChannelMatrix.entry_le_one y x

/-- If the input alphabet $X$ is nonempty, then `Q.Out` is nonempty. -/
theorem FiniteChannel.nonempty_out [Nonempty X] (Q : FiniteChannel X) : Nonempty Q.Out := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := Q.col_sum x₀
  simp [Finset.univ_eq_empty] at hsum

/-- Construct a `FiniteChannel X` from a channel matrix $Q \in \mathbb{R}^{Y \times X}$. -/
@[expose] def FiniteChannel.ofMatrix {Y : Type u} [Fintype Y] (Q : Matrix Y X ℝ)
    (hQ : IsChannelMatrix Q) : FiniteChannel X :=
  { Out := Y, matrix := Q, nonneg := hQ.nonneg, col_sum := hQ.col_sum }
@[simp, grind =] theorem FiniteChannel.ofMatrix_out {Y : Type u} [Fintype Y] (Q : Matrix Y X ℝ)
    (hQ : IsChannelMatrix Q) : (FiniteChannel.ofMatrix Q hQ).Out = Y := by rfl
@[simp, grind =] theorem FiniteChannel.ofMatrix_matrix {Y : Type u} [Fintype Y] (Q : Matrix Y X ℝ)
    (hQ : IsChannelMatrix Q) : (FiniteChannel.ofMatrix Q hQ).matrix = Q := by rfl

/-- Construct a `FiniteChannel X` from a channel matrix $Q \in \mathbb{R}^{Y \times X}$ with `Y`
in an arbitrary universe by reindexing onto `ULift.{u} (Fin (Fintype.card Y))`. -/
@[expose] noncomputable def FiniteChannel.ofAnyOut {Y : Type*} [Fintype Y] (Q : Matrix Y X ℝ)
    (hQ : IsChannelMatrix Q) : FiniteChannel X where
  Out := ULift.{u} (Fin (Fintype.card Y))
  matrix := Matrix.of fun y x ↦ Q ((Fintype.equivFin Y).symm y.down) x
  nonneg y x := hQ.nonneg _ x
  col_sum x := by
    let e : ULift.{u} (Fin (Fintype.card Y)) ≃ Y :=
      Equiv.ulift.trans (Fintype.equivFin Y).symm
    simpa [e] using e.sum_comp (fun y ↦ Q y x) |>.trans (hQ.col_sum x)
@[simp, grind =] theorem FiniteChannel.ofAnyOut_out {Y : Type*} [Fintype Y] (Q : Matrix Y X ℝ)
    (hQ : IsChannelMatrix Q) :
    (FiniteChannel.ofAnyOut Q hQ).Out = ULift.{u} (Fin (Fintype.card Y)) := by rfl
@[simp, grind =] theorem FiniteChannel.ofAnyOut_matrix_apply {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (hQ : IsChannelMatrix Q)
    (y : ULift.{u} (Fin (Fintype.card Y))) (x : X) :
    (FiniteChannel.ofAnyOut Q hQ).matrix y x = Q ((Fintype.equivFin Y).symm y.down) x := by rfl

/-- Noiseless identity channel on a finite alphabet $X$, defined via indicator functions so no
`[DecidableEq X]` binder is required. -/
@[expose] noncomputable def FiniteChannel.idChannel (X : Type u) [Fintype X] :
    FiniteChannel X where
  Out := X
  matrix := Matrix.of fun y x ↦ ({x} : Set X).indicator 1 y
  nonneg y _ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  col_sum x := by classical simp [Set.indicator_apply]
@[simp, grind =] theorem FiniteChannel.idChannel_out (X : Type u) [Fintype X] :
    (FiniteChannel.idChannel X).Out = X := by rfl
@[simp, grind =] theorem FiniteChannel.idChannel_matrix_same [Fintype X] (x : X) :
    (FiniteChannel.idChannel X).matrix x x = 1 := by simp [FiniteChannel.idChannel]
theorem FiniteChannel.idChannel_matrix_of_ne [Fintype X] {y x : X} (h : y ≠ x) :
    (FiniteChannel.idChannel X).matrix y x = 0 := by simp [FiniteChannel.idChannel, h]
theorem FiniteChannel.idChannel_matrix_apply [Fintype X] [DecidableEq X] (y x : X) :
    (FiniteChannel.idChannel X).matrix y x = if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [FiniteChannel.idChannel, h]
theorem FiniteChannel.idChannel_matrix_eq_one [Fintype X] [DecidableEq X] :
    (FiniteChannel.idChannel X).matrix = (1 : Matrix X X ℝ) := by
  dsimp only [FiniteChannel.idChannel]
  ext y x
  by_cases h : y = x <;> simp [Matrix.one_apply, h]

/-- Relabel the output alphabet of a `FiniteChannel` along an equivalence `e : Q.Out ≃ Y`. -/
@[expose] def FiniteChannel.relabel (Q : FiniteChannel X) {Y : Type u} [Fintype Y]
    (e : Q.Out ≃ Y) : FiniteChannel X where
  Out := Y
  matrix := Matrix.of fun y x ↦ Q.matrix (e.symm y) x
  nonneg y x := Q.nonneg (e.symm y) x
  col_sum x := (e.symm.sum_comp (fun y ↦ Q.matrix y x)).trans (Q.col_sum x)
@[simp, grind =] theorem FiniteChannel.relabel_out (Q : FiniteChannel X) {Y : Type u} [Fintype Y]
    (e : Q.Out ≃ Y) : (Q.relabel e).Out = Y := by rfl
@[simp, grind =] theorem FiniteChannel.relabel_matrix_apply (Q : FiniteChannel X) {Y : Type u}
    [Fintype Y] (e : Q.Out ≃ Y) (y : Y) (x : X) :
    (Q.relabel e).matrix y x = Q.matrix (e.symm y) x := by rfl

/-- Indexed direct-sum channel $\bigoplus_{j \in J} p_j Q^{(j)}$ onto
$\Sigma_{j : J} Q(j).\mathrm{Out}$, weighted by a probability vector $p$ on $J$. -/
@[expose] def FiniteChannel.directSum {J : Type u} [Fintype J] (p : J → ℝ)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1)
    (Q : J → FiniteChannel X) : FiniteChannel X where
  Out := Σ j : J, (Q j).Out
  matrix := Matrix.of fun z x ↦ p z.1 * (Q z.1).matrix z.2 x
  nonneg z x := mul_nonneg (hp_nonneg z.1) ((Q z.1).nonneg z.2 x)
  col_sum x := by
    simp only [Matrix.of_apply, Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (Q _).col_sum, mul_one]
    exact hp_sum
@[simp, grind =] theorem FiniteChannel.directSum_out {J : Type u} [Fintype J] (p : J → ℝ)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X) :
    (FiniteChannel.directSum p hp_nonneg hp_sum Q).Out = (Σ j : J, (Q j).Out) := by rfl
@[simp, grind =] theorem FiniteChannel.directSum_matrix_apply {J : Type u} [Fintype J] (p : J → ℝ)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X)
    (z : Σ j : J, (Q j).Out) (x : X) :
    (FiniteChannel.directSum p hp_nonneg hp_sum Q).matrix z x =
      p z.1 * (Q z.1).matrix z.2 x := by rfl

/-- Binary direct-sum channel $p_1 Q_1 \oplus p_2 Q_2$ onto
$Q_1.\mathrm{Out} \oplus Q_2.\mathrm{Out}$. -/
@[expose] def FiniteChannel.directSumTwo {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ = 1) (Q₁ Q₂ : FiniteChannel X) : FiniteChannel X where
  Out := Q₁.Out ⊕ Q₂.Out
  matrix := Matrix.of fun y x ↦
    match y with
    | Sum.inl y₁ => p₁ * Q₁.matrix y₁ x
    | Sum.inr y₂ => p₂ * Q₂.matrix y₂ x
  nonneg y x := by
    cases y with
    | inl y₁ => exact mul_nonneg hp₁ (Q₁.nonneg y₁ x)
    | inr y₂ => exact mul_nonneg hp₂ (Q₂.nonneg y₂ x)
  col_sum x := by
    simp only [Matrix.of_apply, Fintype.sum_sum_type, ← Finset.mul_sum, Q₁.col_sum, Q₂.col_sum,
      mul_one, hp]
@[simp, grind =] theorem FiniteChannel.directSumTwo_out {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ = 1) (Q₁ Q₂ : FiniteChannel X) :
    (FiniteChannel.directSumTwo hp₁ hp₂ hp Q₁ Q₂).Out = (Q₁.Out ⊕ Q₂.Out) := by rfl
@[simp, grind =] theorem FiniteChannel.directSumTwo_matrix_inl {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (Q₁ Q₂ : FiniteChannel X) (y₁ : Q₁.Out) (x : X) :
    (FiniteChannel.directSumTwo hp₁ hp₂ hp Q₁ Q₂).matrix (Sum.inl y₁) x =
      p₁ * Q₁.matrix y₁ x := by rfl
@[simp, grind =] theorem FiniteChannel.directSumTwo_matrix_inr {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (Q₁ Q₂ : FiniteChannel X) (y₂ : Q₂.Out) (x : X) :
    (FiniteChannel.directSumTwo hp₁ hp₂ hp Q₁ Q₂).matrix (Sum.inr y₂) x =
      p₂ * Q₂.matrix y₂ x := by rfl

/-- Zero-padded channel $Q \oplus \mathbf{0}_{Y, X}$ appending all-zero rows indexed by $Y$. -/
@[expose] def FiniteChannel.zeroPad {Y : Type u} [Fintype Y] (Q : FiniteChannel X) :
    FiniteChannel X where
  Out := Q.Out ⊕ Y
  matrix := Matrix.of fun y x ↦
    match y with
    | Sum.inl y₁ => Q.matrix y₁ x
    | Sum.inr _ => 0
  nonneg y x := by
    cases y with
    | inl y₁ => exact Q.nonneg y₁ x
    | inr _ => exact le_rfl
  col_sum x := by simp [Fintype.sum_sum_type, Q.col_sum]
@[simp, grind =] theorem FiniteChannel.zeroPad_out {Y : Type u} [Fintype Y] (Q : FiniteChannel X) :
    (Q.zeroPad (Y := Y)).Out = (Q.Out ⊕ Y) := by rfl
@[simp, grind =] theorem FiniteChannel.zeroPad_matrix_inl {Y : Type u} [Fintype Y]
    (Q : FiniteChannel X) (y : Q.Out) (x : X) :
    (Q.zeroPad (Y := Y)).matrix (Sum.inl y) x = Q.matrix y x := by rfl
@[simp, grind =] theorem FiniteChannel.zeroPad_matrix_inr {Y : Type u} [Fintype Y]
    (Q : FiniteChannel X) (y : Y) (x : X) :
    (Q.zeroPad (Y := Y)).matrix (Sum.inr y) x = 0 := by rfl

/-- Convex combination $\sum_{j \in J} p_j Q^{(j)}$ of channel matrices sharing output alphabet
$Y$. -/
@[expose] def FiniteChannel.convexComb {Y : Type u} [Fintype Y] {J : Type*} [Fintype J]
    (p : J → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1)
    (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)) : FiniteChannel X where
  Out := Y
  matrix := Matrix.of fun y x ↦ ∑ j : J, p j * Q j y x
  nonneg y x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_nonneg j) ((hQ j).nonneg y x)
  col_sum x := by
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hQ _).col_sum, mul_one]
    exact hp_sum
@[simp, grind =] theorem FiniteChannel.convexComb_out {Y : Type u} [Fintype Y] {J : Type*}
    [Fintype J] (p : J → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1)
    (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)) :
    (FiniteChannel.convexComb p hp_nonneg hp_sum Q hQ).Out = Y := by rfl
@[simp, grind =] theorem FiniteChannel.convexComb_matrix_apply {Y : Type u} [Fintype Y]
    {J : Type*} [Fintype J] (p : J → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1)
    (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)) (y : Y) (x : X) :
    (FiniteChannel.convexComb p hp_nonneg hp_sum Q hQ).matrix y x =
      ∑ j : J, p j * Q j y x := by rfl

end ChannelConstructors

/-! ### 2. Local differential privacy -/

/-- A matrix $Q \in \mathbb{R}^{Y \times X}$ is an $\varepsilon$-LDP channel matrix if it is a
channel matrix and satisfies $e^\varepsilon Q_{y, x} - Q_{y, x'} \ge 0$ for all $x, x' \in X$ and
$y \in Y$. -/
def IsEpsLDPMatrix {Y X : Type*} [Fintype Y] (ε : ℝ) (Q : Matrix Y X ℝ) : Prop :=
  IsChannelMatrix Q ∧ ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp ε * Q y x - Q y x'
theorem isEpsLDPMatrix_def {Y X : Type*} [Fintype Y] (ε : ℝ) (Q : Matrix Y X ℝ) :
    IsEpsLDPMatrix ε Q =
      (IsChannelMatrix Q ∧ ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp ε * Q y x - Q y x') := by rfl
@[simp, grind =] theorem isEpsLDPMatrix_iff {Y X : Type*} [Fintype Y] {ε : ℝ} {Q : Matrix Y X ℝ} :
    IsEpsLDPMatrix ε Q ↔
      IsChannelMatrix Q ∧ ∀ x x' : X, ∀ y : Y, 0 ≤ Real.exp ε * Q y x - Q y x' := by rfl

/-- Characterization of `IsEpsLDPMatrix` via $Q_{y, x'} \le e^\varepsilon Q_{y, x}$. -/
theorem isEpsLDPMatrix_iff_le {Y X : Type*} [Fintype Y] {ε : ℝ} {Q : Matrix Y X ℝ} :
    IsEpsLDPMatrix ε Q ↔
      IsChannelMatrix Q ∧ ∀ x x' : X, ∀ y : Y, Q y x' ≤ Real.exp ε * Q y x := by
  simp only [isEpsLDPMatrix_iff, sub_nonneg]

/-- Equivalence between `IsEpsLDPMatrix` and `InformationTheory.IsPureDP` under the complete
adjacency relation on $X$. -/
theorem isEpsLDPMatrix_iff_isPureDP {Y X : Type*} [Fintype Y] {ε : ℝ} {Q : Matrix Y X ℝ} :
    IsEpsLDPMatrix ε Q ↔
      IsChannelMatrix Q ∧ InformationTheory.IsPureDP (fun _ _ : X ↦ True) (fun x y ↦ Q y x) ε := by
  rw [isEpsLDPMatrix_iff_le, InformationTheory.isPureDP_iff, InformationTheory.isApproxDP_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x x' _ S ↦ ?_, fun h x x' y ↦ ?_⟩
  · rw [add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ h x' x y
  · simpa using h (x := x') (x' := x) trivial ({y} : Finset Y)

/-- Left multiplication by any channel matrix preserves `IsEpsLDPMatrix` (post-processing). -/
theorem IsEpsLDPMatrix.mul_left {Z Y X : Type*} [Fintype Z] [Fintype Y] {ε : ℝ}
    {W : Matrix Z Y ℝ} {Q : Matrix Y X ℝ} (hW : IsChannelMatrix W) (hQ : IsEpsLDPMatrix ε Q) :
    IsEpsLDPMatrix ε (W * Q) := by
  rw [isEpsLDPMatrix_iff_le] at hQ ⊢
  refine ⟨hW.mul hQ.1, fun x x' z ↦ ?_⟩
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  calc W z y * Q y x' ≤ W z y * (Real.exp ε * Q y x) :=
        mul_le_mul_of_nonneg_left (hQ.2 x x' y) (hW.nonneg z y)
    _ = Real.exp ε * (W z y * Q y x) := by ring

/-- A finite-output channel $Q$ is $\varepsilon$-locally differentially private if
$e^\varepsilon Q_{y, x} - Q_{y, x'} \ge 0$ for all $x, x' \in X$ and $y \in Q.\mathrm{Out}$. -/
def FiniteChannel.IsEpsLDP {X : Type u} (ε : ℝ) (Q : FiniteChannel X) : Prop :=
  ∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp ε * Q.matrix y x - Q.matrix y x'
theorem FiniteChannel.isEpsLDP_def {X : Type u} (ε : ℝ) (Q : FiniteChannel X) :
    Q.IsEpsLDP ε =
      (∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp ε * Q.matrix y x - Q.matrix y x') := by rfl
@[simp, grind =] theorem FiniteChannel.isEpsLDP_iff {X : Type u} {ε : ℝ} {Q : FiniteChannel X} :
    Q.IsEpsLDP ε ↔ ∀ x x' : X, ∀ y : Q.Out, 0 ≤ Real.exp ε * Q.matrix y x - Q.matrix y x' := by
  rfl

/-- Characterization of `FiniteChannel.IsEpsLDP` via $Q_{y, x'} \le e^\varepsilon Q_{y, x}$. -/
theorem FiniteChannel.isEpsLDP_iff_le {X : Type u} {ε : ℝ} {Q : FiniteChannel X} :
    Q.IsEpsLDP ε ↔ ∀ x x' : X, ∀ y : Q.Out, Q.matrix y x' ≤ Real.exp ε * Q.matrix y x := by
  simp only [FiniteChannel.isEpsLDP_iff, sub_nonneg]

/-- Equivalence between `Q.IsEpsLDP ε` and `IsEpsLDPMatrix ε Q.matrix`. -/
theorem FiniteChannel.isEpsLDP_iff_isEpsLDPMatrix {X : Type u} {ε : ℝ} {Q : FiniteChannel X} :
    Q.IsEpsLDP ε ↔ IsEpsLDPMatrix ε Q.matrix := by
  rw [isEpsLDPMatrix_iff, ← FiniteChannel.isEpsLDP_iff]
  exact ⟨fun h ↦ ⟨Q.isChannelMatrix, h⟩, fun h ↦ h.2⟩

/-- Set $\mathcal{Q}_{X, \varepsilon}$ of all $\varepsilon$-LDP finite-output channels on $X$. -/
def epsLDPChannels (X : Type u) (ε : ℝ) : Set (FiniteChannel X) := {Q | Q.IsEpsLDP ε}
theorem epsLDPChannels_def (X : Type u) (ε : ℝ) : epsLDPChannels X ε = {Q | Q.IsEpsLDP ε} := by
  rfl
@[simp, grind =] theorem mem_epsLDPChannels_iff {X : Type u} {ε : ℝ} {Q : FiniteChannel X} :
    Q ∈ epsLDPChannels X ε ↔ Q.IsEpsLDP ε := by rfl

/-- Constant uninformative channel onto `PUnit`, mapping every input to the unique output. -/
@[expose] def FiniteChannel.trivialChannel (X : Type u) : FiniteChannel X where
  Out := PUnit
  matrix := Matrix.of fun _ _ ↦ 1
  nonneg _ _ := zero_le_one
  col_sum _ := by simp

/-- For every $\varepsilon \ge 0$, the set $\mathcal{Q}_{X, \varepsilon}$ of $\varepsilon$-LDP
channels is nonempty, witnessed by `FiniteChannel.trivialChannel X`. -/
theorem epsLDPChannels_nonempty {X : Type u} (ε : ℝ) (hε : 0 ≤ ε) :
    (epsLDPChannels X ε).Nonempty := by
  refine ⟨FiniteChannel.trivialChannel X, ?_⟩
  rw [mem_epsLDPChannels_iff, FiniteChannel.isEpsLDP_iff]
  intro _ _ _
  change (0 : ℝ) ≤ Real.exp ε * 1 - 1
  simpa using Real.one_le_exp hε

/-! ### 3. Blackwell order, equivalence, and maximal channels -/

/-- Blackwell dominance $Q_2 \precsim Q_1$ (`Q₁` dominates `Q₂`): there exists a post-processing
channel matrix $W$ such that $Q_2 = W Q_1$. -/
def BlackwellDom {X : Type u} (Q₂ Q₁ : FiniteChannel X) : Prop :=
  ∃ W : Matrix Q₂.Out Q₁.Out ℝ, IsChannelMatrix W ∧ Q₂.matrix = W * Q₁.matrix
theorem blackwellDom_def {X : Type u} (Q₂ Q₁ : FiniteChannel X) :
    BlackwellDom Q₂ Q₁ =
      (∃ W : Matrix Q₂.Out Q₁.Out ℝ, IsChannelMatrix W ∧ Q₂.matrix = W * Q₁.matrix) := by rfl
@[simp, grind =] theorem blackwellDom_iff {X : Type u} {Q₂ Q₁ : FiniteChannel X} :
    BlackwellDom Q₂ Q₁ ↔
      ∃ W : Matrix Q₂.Out Q₁.Out ℝ, IsChannelMatrix W ∧ Q₂.matrix = W * Q₁.matrix := by rfl

/-- Blackwell dominance is reflexive. -/
theorem BlackwellDom.refl {X : Type u} (Q : FiniteChannel X) : BlackwellDom Q Q := by
  classical
  exact blackwellDom_iff.mpr ⟨1, isChannelMatrix_one, (Matrix.one_mul Q.matrix).symm⟩

/-- Blackwell dominance is transitive. -/
theorem BlackwellDom.trans {X : Type u} {Q₁ Q₂ Q₃ : FiniteChannel X}
    (h₁₂ : BlackwellDom Q₁ Q₂) (h₂₃ : BlackwellDom Q₂ Q₃) : BlackwellDom Q₁ Q₃ := by
  rcases blackwellDom_iff.mp h₁₂ with ⟨W₁, hW₁, heq₁⟩
  rcases blackwellDom_iff.mp h₂₃ with ⟨W₂, hW₂, heq₂⟩
  exact blackwellDom_iff.mpr ⟨W₁ * W₂, hW₁.mul hW₂, by rw [heq₁, heq₂, Matrix.mul_assoc]⟩

/-- The noiseless identity channel `FiniteChannel.idChannel X` Blackwell-dominates every
finite-output channel on $X$. -/
theorem blackwellDom_idChannel {X : Type u} [Fintype X] (Q : FiniteChannel X) :
    BlackwellDom Q (FiniteChannel.idChannel X) := by
  classical
  have hEq : Q.matrix = Q.matrix * Matrix.of fun y x ↦ ({x} : Set X).indicator 1 y := by
    ext y x
    rw [Matrix.mul_apply]
    simp [Set.indicator_apply]
  exact blackwellDom_iff.mpr ⟨Q.matrix, Q.isChannelMatrix, hEq⟩

/-- Post-processing under Blackwell dominance preserves $\varepsilon$-LDP. -/
theorem FiniteChannel.IsEpsLDP.of_blackwellDom {X : Type u} {ε : ℝ} {Q₂ Q₁ : FiniteChannel X}
    (hdom : BlackwellDom Q₂ Q₁) (hQ₁ : Q₁.IsEpsLDP ε) : Q₂.IsEpsLDP ε := by
  rcases blackwellDom_iff.mp hdom with ⟨W, hW, heq⟩
  rw [FiniteChannel.isEpsLDP_iff_isEpsLDPMatrix] at hQ₁ ⊢
  rw [heq]
  exact hQ₁.mul_left hW

/-- Markov kernel `Kernel X Y` associated to a channel matrix $Q \in \mathbb{R}^{Y \times X}$ on a
discrete measurable input space $X$. -/
noncomputable def IsChannelMatrix.toKernel {Y X : Type*} [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) : ProbabilityTheory.Kernel X Y where
  toFun x := hQ.isDiscreteMarkovKernel.toMeasure x
  measurable' := Measurable.of_discrete

/-- `hQ.toKernel` is a Markov kernel. -/
instance IsChannelMatrix.isMarkovKernel_toKernel {Y X : Type*} [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) :
    ProbabilityTheory.IsMarkovKernel hQ.toKernel :=
  ⟨fun x ↦ hQ.isDiscreteMarkovKernel.toMeasure_isProbabilityMeasure x⟩

@[simp, grind =] theorem IsChannelMatrix.toKernel_singleton {Y X : Type*} [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) (x : X) (y : Y) :
    hQ.toKernel x {y} = ENNReal.ofReal (Q y x) := by
  dsimp [IsChannelMatrix.toKernel]
  rw [InformationTheory.IsDiscreteMarkovKernel.toMeasure_apply]
  exact (hQ.isDiscreteMarkovKernel x).toMeasure_toPMF_singleton y

@[simp, grind =] theorem IsChannelMatrix.measureReal_toKernel_singleton {Y X : Type*} [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) (x : X) (y : Y) :
    (hQ.toKernel x).real {y} = Q y x := by
  dsimp [IsChannelMatrix.toKernel]
  exact hQ.isDiscreteMarkovKernel.measureReal_toMeasure_singleton x y

/-- Matrix garbling $Q_2 = W Q_1$ on discrete measurable finite output spaces is equivalent to
`ProbabilityTheory.IsBlackwellSufficient hQ₁.toKernel hQ₂.toKernel`. -/
theorem exists_isChannelMatrix_mul_eq_iff_isBlackwellSufficient
    {X Y₁ Y₂ : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y₁] [MeasurableSpace Y₁] [DiscreteMeasurableSpace Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [DiscreteMeasurableSpace Y₂]
    {Q₁ : Matrix Y₁ X ℝ} {Q₂ : Matrix Y₂ X ℝ}
    (hQ₁ : IsChannelMatrix Q₁) (hQ₂ : IsChannelMatrix Q₂) :
    (∃ W : Matrix Y₂ Y₁ ℝ, IsChannelMatrix W ∧ Q₂ = W * Q₁) ↔
      ProbabilityTheory.IsBlackwellSufficient hQ₁.toKernel hQ₂.toKernel := by
  rw [ProbabilityTheory.isBlackwellSufficient_iff]
  constructor
  · rintro ⟨W, hW, hEq⟩
    refine ⟨hW.toKernel, inferInstance, ?_⟩
    ext x : 1
    rw [Measure.ext_iff_singleton]
    intro y₂
    rw [hQ₂.toKernel_singleton, Kernel.comp_apply' _ _ _ (measurableSet_singleton y₂),
      lintegral_fintype]
    simp_rw [hW.toKernel_singleton, hQ₁.toKernel_singleton,
      ← ENNReal.ofReal_mul (hW.nonneg y₂ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y₁ _ ↦ mul_nonneg (hW.nonneg y₂ y₁) (hQ₁.nonneg y₁ x)),
      ← Matrix.mul_apply, ← hEq]
  · rintro ⟨M, hM, hEq⟩
    let W : Matrix Y₂ Y₁ ℝ := Matrix.of fun y₂ y₁ ↦ (M y₁).real {y₂}
    have hW : IsChannelMatrix W := isChannelMatrix_iff.mpr
      ⟨fun _ _ ↦ measureReal_nonneg, fun y₁ ↦ InformationTheory.sum_probReal_singleton (M y₁)⟩
    refine ⟨W, hW, ?_⟩
    ext y₂ x
    have hx := congr_arg (fun κ : Kernel X Y₂ ↦ (κ x).real {y₂}) hEq
    simp only [hQ₂.measureReal_toKernel_singleton, Measure.real_def,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton y₂), lintegral_fintype] at hx
    rw [hx, ENNReal.toReal_sum (fun y₁ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [ENNReal.toReal_mul, ← Measure.real_def, hQ₁.toKernel_singleton,
      ENNReal.toReal_ofReal (hQ₁.nonneg y₁ x)]
    rfl

/-- Mutual Blackwell dominance $Q_1 \sim Q_2$ between finite-output channels. -/
def BlackwellEquiv {X : Type u} (Q₁ Q₂ : FiniteChannel X) : Prop :=
  BlackwellDom Q₁ Q₂ ∧ BlackwellDom Q₂ Q₁
theorem blackwellEquiv_def {X : Type u} (Q₁ Q₂ : FiniteChannel X) :
    BlackwellEquiv Q₁ Q₂ = (BlackwellDom Q₁ Q₂ ∧ BlackwellDom Q₂ Q₁) := by rfl
@[simp, grind =] theorem blackwellEquiv_iff {X : Type u} {Q₁ Q₂ : FiniteChannel X} :
    BlackwellEquiv Q₁ Q₂ ↔ BlackwellDom Q₁ Q₂ ∧ BlackwellDom Q₂ Q₁ := by rfl

/-- Blackwell equivalence is reflexive. -/
theorem BlackwellEquiv.refl {X : Type u} (Q : FiniteChannel X) : BlackwellEquiv Q Q :=
  blackwellEquiv_iff.mpr ⟨BlackwellDom.refl Q, BlackwellDom.refl Q⟩

/-- Blackwell equivalence is symmetric. -/
@[symm] theorem BlackwellEquiv.symm {X : Type u} {Q₁ Q₂ : FiniteChannel X}
    (h : BlackwellEquiv Q₁ Q₂) : BlackwellEquiv Q₂ Q₁ :=
  blackwellEquiv_iff.mpr (blackwellEquiv_iff.mp h).symm

/-- Blackwell equivalence is transitive. -/
theorem BlackwellEquiv.trans {X : Type u} {Q₁ Q₂ Q₃ : FiniteChannel X}
    (h₁₂ : BlackwellEquiv Q₁ Q₂) (h₂₃ : BlackwellEquiv Q₂ Q₃) : BlackwellEquiv Q₁ Q₃ := by
  rcases blackwellEquiv_iff.mp h₁₂ with ⟨h₁₂a, h₁₂b⟩
  rcases blackwellEquiv_iff.mp h₂₃ with ⟨h₂₃a, h₂₃b⟩
  exact blackwellEquiv_iff.mpr ⟨h₁₂a.trans h₂₃a, h₂₃b.trans h₁₂b⟩

/-- Setoid on `FiniteChannel X` induced by mutual Blackwell dominance `BlackwellEquiv`. -/
def blackwellSetoid (X : Type u) : Setoid (FiniteChannel X) where
  r := BlackwellEquiv
  iseqv := ⟨BlackwellEquiv.refl, BlackwellEquiv.symm, BlackwellEquiv.trans⟩
@[simp, grind =] theorem blackwellSetoid_rel {X : Type u} {Q₁ Q₂ : FiniteChannel X} :
    (blackwellSetoid X).r Q₁ Q₂ ↔ BlackwellEquiv Q₁ Q₂ := by rfl

/-- A channel $Q$ is Blackwell-maximal in a class $C \subseteq \mathcal{P}(X \to *)$ if $Q \in C$
and every $B \in C$ dominating $Q$ ($Q \precsim B$) is also dominated by $Q$ ($B \precsim Q$). -/
def IsMaximalIn {X : Type u} (C : Set (FiniteChannel X)) (Q : FiniteChannel X) : Prop :=
  Q ∈ C ∧ ∀ B ∈ C, BlackwellDom Q B → BlackwellDom B Q
theorem isMaximalIn_def {X : Type u} (C : Set (FiniteChannel X)) (Q : FiniteChannel X) :
    IsMaximalIn C Q = (Q ∈ C ∧ ∀ B ∈ C, BlackwellDom Q B → BlackwellDom B Q) := by rfl
@[simp, grind =] theorem isMaximalIn_iff {X : Type u} {C : Set (FiniteChannel X)}
    {Q : FiniteChannel X} :
    IsMaximalIn C Q ↔ Q ∈ C ∧ ∀ B ∈ C, BlackwellDom Q B → BlackwellDom B Q := by rfl

/-- Set $\max(C)$ of all Blackwell-maximal channels in $C$. -/
def maxChannels {X : Type u} (C : Set (FiniteChannel X)) : Set (FiniteChannel X) :=
  {Q | IsMaximalIn C Q}
theorem maxChannels_def {X : Type u} (C : Set (FiniteChannel X)) :
    maxChannels C = {Q | IsMaximalIn C Q} := by rfl
@[simp, grind =] theorem mem_maxChannels_iff {X : Type u} {C : Set (FiniteChannel X)}
    {Q : FiniteChannel X} : Q ∈ maxChannels C ↔ IsMaximalIn C Q := by rfl

/-- Set $\max(\mathcal{Q}_{X, \varepsilon})$ of Blackwell-maximal $\varepsilon$-LDP channels. -/
def maxLDPChannels (X : Type u) (ε : ℝ) : Set (FiniteChannel X) :=
  maxChannels (epsLDPChannels X ε)
theorem maxLDPChannels_def (X : Type u) (ε : ℝ) :
    maxLDPChannels X ε = maxChannels (epsLDPChannels X ε) := by rfl
@[simp, grind =] theorem mem_maxLDPChannels_iff {X : Type u} {ε : ℝ} {Q : FiniteChannel X} :
    Q ∈ maxLDPChannels X ε ↔ IsMaximalIn (epsLDPChannels X ε) Q := by rfl

/-- Blackwell maximality in $C$ is preserved under Blackwell equivalence within $C$. -/
theorem IsMaximalIn.of_blackwellEquiv {X : Type u} {C : Set (FiniteChannel X)}
    {Q Q' : FiniteChannel X} (hQ : IsMaximalIn C Q) (hQ' : Q' ∈ C)
    (heq : BlackwellEquiv Q Q') : IsMaximalIn C Q' := by
  rcases isMaximalIn_iff.mp hQ with ⟨_, hmax⟩
  rcases blackwellEquiv_iff.mp heq with ⟨hQQ', _⟩
  exact isMaximalIn_iff.mpr ⟨hQ', fun B hB hdom ↦ (hmax B hB (hQQ'.trans hdom)).trans hQQ'⟩

/-! ### 4. Group actions on channels and $G$-invariant LDP channels -/

/-- Explicit left group action $\sigma : G \to (Y \to Y)$ of a group $G$ on a type $Y$, bundled as
data so multiple output-alphabet actions coexist without typeclass diamonds. -/
structure GroupActionOn (G : Type*) [Group G] (Y : Type*) where
  /-- Action map $(g, y) \mapsto \sigma_g(y)$. -/
  act : G → Y → Y
  /-- Identity action law $\sigma_1(y) = y$. -/
  one_act : ∀ y, act 1 y = y
  /-- Multiplicative action law $\sigma_{g h}(y) = \sigma_g(\sigma_h(y))$. -/
  mul_act : ∀ g h y, act (g * h) y = act g (act h y)

section GroupActions
variable {G : Type*} [Group G] {Y : Type*}

@[simp, grind =] theorem GroupActionOn.act_one (σ : GroupActionOn G Y) (y : Y) :
    σ.act 1 y = y := σ.one_act y

@[simp, grind =] theorem GroupActionOn.act_inv_self (σ : GroupActionOn G Y) (g : G) (y : Y) :
    σ.act g⁻¹ (σ.act g y) = y := by rw [← σ.mul_act, inv_mul_cancel, σ.one_act]

@[simp, grind =] theorem GroupActionOn.act_self_inv (σ : GroupActionOn G Y) (g : G) (y : Y) :
    σ.act g (σ.act g⁻¹ y) = y := by rw [← σ.mul_act, mul_inv_cancel, σ.one_act]

/-- Permutation equivalence $y \mapsto \sigma_g(y)$ induced by an element $g \in G$. -/
def GroupActionOn.equiv (σ : GroupActionOn G Y) (g : G) : Y ≃ Y where
  toFun := σ.act g
  invFun := σ.act g⁻¹
  left_inv := σ.act_inv_self g
  right_inv := σ.act_self_inv g
@[simp, grind =] theorem GroupActionOn.equiv_apply (σ : GroupActionOn G Y) (g : G) (y : Y) :
    σ.equiv g y = σ.act g y := by rfl
@[simp, grind =] theorem GroupActionOn.equiv_symm_apply (σ : GroupActionOn G Y) (g : G) (y : Y) :
    (σ.equiv g).symm y = σ.act g⁻¹ y := by rfl

end GroupActions

/-- Canonical `GroupActionOn G Y` induced by a `[MulAction G Y]` typeclass instance. -/
def GroupActionOn.ofMulAction (G Y : Type*) [Group G] [MulAction G Y] : GroupActionOn G Y where
  act g y := g • y
  one_act := MulAction.one_smul
  mul_act := mul_smul
@[simp, grind =] theorem GroupActionOn.ofMulAction_act {G Y : Type*} [Group G] [MulAction G Y]
    (g : G) (y : Y) : (GroupActionOn.ofMulAction G Y).act g y = g • y := by rfl

/-- Trivial group action $\sigma_g(y) = y$ of $G$ on $Y$. -/
def GroupActionOn.trivial (G Y : Type*) [Group G] : GroupActionOn G Y where
  act _ y := y
  one_act _ := rfl
  mul_act _ _ _ := rfl
@[simp, grind =] theorem GroupActionOn.trivial_act {G Y : Type*} [Group G] (g : G) (y : Y) :
    (GroupActionOn.trivial G Y).act g y = y := by rfl

/-- Induced left group action $(g \circ_\sigma Q)_{y, x} = Q_{\sigma_{g^{-1}}(y), g^{-1} x}$ on
matrices $Q \in \mathbb{R}^{Y \times X}$. -/
def actMatrix {G Y X : Type*} [Group G] [MulAction G X] (σ : GroupActionOn G Y) (g : G)
    (Q : Matrix Y X ℝ) : Matrix Y X ℝ :=
  Matrix.of fun y x ↦ Q (σ.act g⁻¹ y) (g⁻¹ • x)
theorem actMatrix_def {G Y X : Type*} [Group G] [MulAction G X] (σ : GroupActionOn G Y) (g : G)
    (Q : Matrix Y X ℝ) :
    actMatrix σ g Q = Matrix.of fun y x ↦ Q (σ.act g⁻¹ y) (g⁻¹ • x) := by rfl
@[simp, grind =] theorem actMatrix_apply {G Y X : Type*} [Group G] [MulAction G X]
    (σ : GroupActionOn G Y) (g : G) (Q : Matrix Y X ℝ) (y : Y) (x : X) :
    actMatrix σ g Q y x = Q (σ.act g⁻¹ y) (g⁻¹ • x) := by rfl
@[simp, grind =] theorem actMatrix_one {G Y X : Type*} [Group G] [MulAction G X]
    (σ : GroupActionOn G Y) (Q : Matrix Y X ℝ) : actMatrix σ 1 Q = Q := by ext y x; simp

/-- Multiplicative law $(g h) \circ_\sigma Q = g \circ_\sigma (h \circ_\sigma Q)$ for
`actMatrix`. -/
theorem actMatrix_mul {G Y X : Type*} [Group G] [MulAction G X] (σ : GroupActionOn G Y) (g h : G)
    (Q : Matrix Y X ℝ) : actMatrix σ (g * h) Q = actMatrix σ g (actMatrix σ h Q) := by
  ext y x; simp [mul_inv_rev, σ.mul_act, mul_smul]

/-- Acting on a channel matrix via `actMatrix` yields a channel matrix. -/
theorem IsChannelMatrix.actMatrix {G Y X : Type*} [Group G] [MulAction G X] [Fintype Y]
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) (σ : GroupActionOn G Y) (g : G) :
    IsChannelMatrix (Papers.arxiv_2605_02319.actMatrix σ g Q) := by
  rw [isChannelMatrix_iff]
  refine ⟨fun y x ↦ by simp [hQ.nonneg], fun x ↦ ?_⟩
  simpa using ((σ.equiv g⁻¹).sum_comp (fun y ↦ Q y (g⁻¹ • x))).trans (hQ.col_sum (g⁻¹ • x))

/-- Acting on an $\varepsilon$-LDP matrix via `actMatrix` preserves `IsEpsLDPMatrix`. -/
theorem IsEpsLDPMatrix.actMatrix {G Y X : Type*} [Group G] [MulAction G X] [Fintype Y]
    {ε : ℝ} {Q : Matrix Y X ℝ} (hQ : IsEpsLDPMatrix ε Q) (σ : GroupActionOn G Y) (g : G) :
    IsEpsLDPMatrix ε (Papers.arxiv_2605_02319.actMatrix σ g Q) := by
  rcases isEpsLDPMatrix_iff.mp hQ with ⟨hch, hldp⟩
  refine isEpsLDPMatrix_iff.mpr ⟨hch.actMatrix σ g, fun x x' y ↦ ?_⟩
  rw [actMatrix_apply, actMatrix_apply]
  exact hldp (g⁻¹ • x) (g⁻¹ • x') (σ.act g⁻¹ y)

/-- Induced group action $g \circ_\sigma Q$ on a finite-output channel $Q$. -/
@[expose] def FiniteChannel.act {G : Type*} {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G) : FiniteChannel X where
  Out := Q.Out
  matrix := actMatrix σ g Q.matrix
  nonneg := (Q.isChannelMatrix.actMatrix σ g).nonneg
  col_sum := (Q.isChannelMatrix.actMatrix σ g).col_sum
@[simp, grind =] theorem FiniteChannel.act_out {G : Type*} {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G) :
    (Q.act σ g).Out = Q.Out := by rfl
@[simp, grind =] theorem FiniteChannel.act_matrix {G : Type*} {X : Type u} [Group G]
    [MulAction G X] (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G) :
    (Q.act σ g).matrix = actMatrix σ g Q.matrix := by rfl

/-- Group action `FiniteChannel.act` preserves $\varepsilon$-LDP. -/
theorem FiniteChannel.IsEpsLDP.act {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {ε : ℝ} {Q : FiniteChannel X} (hQ : Q.IsEpsLDP ε) (σ : GroupActionOn G Q.Out) (g : G) :
    (Q.act σ g).IsEpsLDP ε := by
  rw [FiniteChannel.isEpsLDP_iff] at hQ ⊢
  dsimp only [FiniteChannel.act]
  intro x x' y
  rw [actMatrix_apply, actMatrix_apply]
  exact hQ (g⁻¹ • x) (g⁻¹ • x') (σ.act g⁻¹ y)

/-- A channel $Q$ is $G$-invariant with respect to a specific output action $\sigma$ if
$g \circ_\sigma Q = Q$ for all $g \in G$. -/
def FiniteChannel.IsGInvariantWRT {G : Type*} {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) : Prop :=
  ∀ g : G, (Q.act σ g).matrix = Q.matrix
theorem FiniteChannel.isGInvariantWRT_def {G : Type*} {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) :
    Q.IsGInvariantWRT σ = (∀ g : G, (Q.act σ g).matrix = Q.matrix) := by rfl
@[simp, grind =] theorem FiniteChannel.isGInvariantWRT_iff {G : Type*} {X : Type u} [Group G]
    [MulAction G X] {Q : FiniteChannel X} {σ : GroupActionOn G Q.Out} :
    Q.IsGInvariantWRT σ ↔ ∀ g : G, actMatrix σ g Q.matrix = Q.matrix := by rfl

/-- A channel $Q$ is $G$-invariant if there exists an output action $\sigma$ on `Q.Out` with
respect to which $Q$ is $G$-invariant. -/
def FiniteChannel.IsGInvariant (G : Type*) {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) : Prop :=
  ∃ σ : GroupActionOn G Q.Out, Q.IsGInvariantWRT σ
theorem FiniteChannel.isGInvariant_def (G : Type*) {X : Type u} [Group G] [MulAction G X]
    (Q : FiniteChannel X) :
    Q.IsGInvariant G = ∃ σ : GroupActionOn G Q.Out, Q.IsGInvariantWRT σ := by rfl
@[simp, grind =] theorem FiniteChannel.isGInvariant_iff {G : Type*} {X : Type u} [Group G]
    [MulAction G X] {Q : FiniteChannel X} :
    Q.IsGInvariant G ↔ ∃ σ : GroupActionOn G Q.Out, Q.IsGInvariantWRT σ := by rfl

/-- Set $\mathcal{Q}_{X, \varepsilon}^G$ of all $G$-invariant $\varepsilon$-LDP channels on $X$. -/
def gInvLDPChannels (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    Set (FiniteChannel X) := {Q ∈ epsLDPChannels X ε | Q.IsGInvariant G}
theorem gInvLDPChannels_def (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    gInvLDPChannels G X ε = {Q ∈ epsLDPChannels X ε | Q.IsGInvariant G} := by rfl
@[simp, grind =] theorem mem_gInvLDPChannels_iff {G : Type*} {X : Type u} [Group G]
    [MulAction G X] {ε : ℝ} {Q : FiniteChannel X} :
    Q ∈ gInvLDPChannels G X ε ↔ Q ∈ epsLDPChannels X ε ∧ Q.IsGInvariant G := by rfl

/-- Set $\max^G(\mathcal{Q}_{X, \varepsilon}) := \max(\mathcal{Q}_{X, \varepsilon}) \cap
\mathcal{Q}_{X, \varepsilon}^G$ of $G$-invariant Blackwell-maximal $\varepsilon$-LDP channels. -/
def gInvMaxLDPChannels (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    Set (FiniteChannel X) := maxLDPChannels X ε ∩ gInvLDPChannels G X ε
theorem gInvMaxLDPChannels_def (G : Type*) (X : Type u) [Group G] [MulAction G X] (ε : ℝ) :
    gInvMaxLDPChannels G X ε = maxLDPChannels X ε ∩ gInvLDPChannels G X ε := by rfl
@[simp, grind =] theorem mem_gInvMaxLDPChannels_iff {G : Type*} {X : Type u} [Group G]
    [MulAction G X] {ε : ℝ} {Q : FiniteChannel X} :
    Q ∈ gInvMaxLDPChannels G X ε ↔ Q ∈ maxLDPChannels X ε ∧ Q ∈ gInvLDPChannels G X ε := by rfl

/-! ### 5. Functional properties of channel maps -/

/-- Data-Processing Inequality (DPI):
$Q \precsim \tilde{Q} \Rightarrow R^*(\tilde{Q}) \le R^*(Q)$. -/
def SatisfiesDPI {X : Type u} (Rstar : FiniteChannel X → ℝ) : Prop :=
  ∀ Q Qtilde : FiniteChannel X, BlackwellDom Q Qtilde → Rstar Qtilde ≤ Rstar Q
theorem satisfiesDPI_def {X : Type u} (Rstar : FiniteChannel X → ℝ) :
    SatisfiesDPI Rstar =
      (∀ Q Qtilde : FiniteChannel X, BlackwellDom Q Qtilde → Rstar Qtilde ≤ Rstar Q) := by rfl
@[simp, grind =] theorem satisfiesDPI_iff {X : Type u} {Rstar : FiniteChannel X → ℝ} :
    SatisfiesDPI Rstar ↔
      ∀ Q Qtilde : FiniteChannel X, BlackwellDom Q Qtilde → Rstar Qtilde ≤ Rstar Q := by rfl

/-- Any functional satisfying DPI assigns equal values to Blackwell-equivalent channels. -/
theorem SatisfiesDPI.eq_of_blackwellEquiv {X : Type u} {Rstar : FiniteChannel X → ℝ}
    (h : SatisfiesDPI Rstar) {Q₁ Q₂ : FiniteChannel X} (heq : BlackwellEquiv Q₁ Q₂) :
    Rstar Q₁ = Rstar Q₂ := by
  rw [satisfiesDPI_iff] at h
  rcases blackwellEquiv_iff.mp heq with ⟨h₁₂, h₂₁⟩
  exact le_antisymm (h Q₂ Q₁ h₂₁) (h Q₁ Q₂ h₁₂)

/-- On a finite input alphabet $X$, any functional satisfying DPI is bounded below on every set of
channels by its value at `FiniteChannel.idChannel X`. -/
theorem SatisfiesDPI.bddBelow {X : Type u} [Finite X] {Rstar : FiniteChannel X → ℝ}
    (h : SatisfiesDPI Rstar) (S : Set (FiniteChannel X)) : BddBelow (Rstar '' S) := by
  cases nonempty_fintype X
  rw [satisfiesDPI_iff] at h
  refine ⟨Rstar (FiniteChannel.idChannel X), ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact h Q (FiniteChannel.idChannel X) (blackwellDom_idChannel Q)

/-- Direct-Sum Quasi-Convexity (DS-QCVX):
$R^*(\bigoplus_j p_j Q^{(j)}) \le \max_j R^*(Q^{(j)})$. -/
def SatisfiesDSQCVX {X : Type u} (Rstar : FiniteChannel X → ℝ) : Prop :=
  ∀ {J : Type u} [Fintype J] [Nonempty J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
    Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Rstar (Q j))
theorem satisfiesDSQCVX_def {X : Type u} (Rstar : FiniteChannel X → ℝ) :
    SatisfiesDSQCVX Rstar =
      (∀ {J : Type u} [Fintype J] [Nonempty J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
        Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Rstar (Q j))) := by rfl
@[simp, grind =] theorem satisfiesDSQCVX_iff {X : Type u} {Rstar : FiniteChannel X → ℝ} :
    SatisfiesDSQCVX Rstar ↔
      ∀ {J : Type u} [Fintype J] [Nonempty J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
        Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Rstar (Q j)) := by rfl

/-- Direct-Sum Additivity (DSA):
$R^*(\bigoplus_j p_j Q^{(j)}) = \sum_j p_j R^*(Q^{(j)})$. -/
def SatisfiesDSA {X : Type u} (Rstar : FiniteChannel X → ℝ) : Prop :=
  ∀ {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
    Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) = ∑ j : J, p j * Rstar (Q j)
theorem satisfiesDSA_def {X : Type u} (Rstar : FiniteChannel X → ℝ) :
    SatisfiesDSA Rstar =
      (∀ {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
        Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) = ∑ j : J, p j * Rstar (Q j)) := by rfl
@[simp, grind =] theorem satisfiesDSA_iff {X : Type u} {Rstar : FiniteChannel X → ℝ} :
    SatisfiesDSA Rstar ↔
      ∀ {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X),
        Rstar (FiniteChannel.directSum p hp_nn hp_sum Q) = ∑ j : J, p j * Rstar (Q j) := by rfl

/-- Concavity (CCV) on fixed output alphabets:
$\sum_j p_j R^*(Q^{(j)}) \le R^*(\sum_j p_j Q^{(j)})$. -/
def SatisfiesCCV {X : Type u} (Rstar : FiniteChannel X → ℝ) : Prop :=
  ∀ {Y : Type u} [Fintype Y] {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j : J, p j = 1) (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)),
    ∑ j : J, p j * Rstar (FiniteChannel.ofMatrix (Q j) (hQ j)) ≤
      Rstar (FiniteChannel.convexComb p hp_nn hp_sum Q hQ)
theorem satisfiesCCV_def {X : Type u} (Rstar : FiniteChannel X → ℝ) :
    SatisfiesCCV Rstar =
      (∀ {Y : Type u} [Fintype Y] {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)),
        ∑ j : J, p j * Rstar (FiniteChannel.ofMatrix (Q j) (hQ j)) ≤
          Rstar (FiniteChannel.convexComb p hp_nn hp_sum Q hQ)) := by rfl
@[simp, grind =] theorem satisfiesCCV_iff {X : Type u} {Rstar : FiniteChannel X → ℝ} :
    SatisfiesCCV Rstar ↔
      ∀ {Y : Type u} [Fintype Y] {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
        (hp_sum : ∑ j : J, p j = 1) (Q : J → Matrix Y X ℝ) (hQ : ∀ j, IsChannelMatrix (Q j)),
        ∑ j : J, p j * Rstar (FiniteChannel.ofMatrix (Q j) (hQ j)) ≤
          Rstar (FiniteChannel.convexComb p hp_nn hp_sum Q hQ) := by rfl

/-- $G$-invariance of a functional $R^* : \mathcal{P}(X \to *) \to \mathbb{R}$:
$R^*(g \circ_\sigma Q) = R^*(Q)$ for all $Q$, output actions $\sigma$, and $g \in G$. -/
def IsGInvariantMap (G : Type*) {X : Type u} [Group G] [MulAction G X]
    (Rstar : FiniteChannel X → ℝ) : Prop :=
  ∀ (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G), Rstar (Q.act σ g) = Rstar Q
theorem isGInvariantMap_def (G : Type*) {X : Type u} [Group G] [MulAction G X]
    (Rstar : FiniteChannel X → ℝ) :
    IsGInvariantMap G Rstar =
      (∀ (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G),
        Rstar (Q.act σ g) = Rstar Q) := by rfl
@[simp, grind =] theorem isGInvariantMap_iff {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {Rstar : FiniteChannel X → ℝ} :
    IsGInvariantMap G Rstar ↔
      ∀ (Q : FiniteChannel X) (σ : GroupActionOn G Q.Out) (g : G),
        Rstar (Q.act σ g) = Rstar Q := by rfl

/-! ### 6. Privacy-preserving statistical decision-making scenarios and risks -/

/-- A statistical decision-making scenario $(\Theta, X, P_{X|\vartheta}, A, l)$ with parameter
space $\Theta$, finite raw-data alphabet $X$, measurable data-generating model `model`, decision
space $A$, and jointly measurable uniformly bounded loss function `loss`. -/
structure DecisionScenario (Θ : Type*) (X : Type u) (A : Type*)
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] where
  /-- Conditional probability mass $P_{X|\vartheta}(x \mid \theta)$. -/
  model : Θ → X → ℝ
  /-- Nonnegativity of `model`. -/
  model_nonneg : ∀ θ x, 0 ≤ model θ x
  /-- Normalization $\sum_{x \in X} P_{X|\vartheta}(x \mid \theta) = 1$ for every $\theta$. -/
  model_sum : ∀ θ, ∑ x : X, model θ x = 1
  /-- Measurability of $\theta \mapsto P_{X|\vartheta}(x \mid \theta)$ for each $x \in X$. -/
  model_measurable : ∀ x, Measurable (fun θ ↦ model θ x)
  /-- Loss function $l : \Theta \times A \to \mathbb{R}$. -/
  loss : Θ → A → ℝ
  /-- Joint measurability of $(\theta, a) \mapsto l(\theta, a)$. -/
  loss_measurable : Measurable (Function.uncurry loss)
  /-- Uniform boundedness of the loss function on $\Theta \times A$. -/
  loss_bdd : ∃ B : ℝ, ∀ θ a, |loss θ a| ≤ B

/-- A randomized decision rule $P_{A|Y} \in \mathcal{P}(Y \to A)$ assigns a probability measure on
the decision space $A$ to each observation $y \in Y$. -/
abbrev DecisionRule (Y : Type*) (A : Type*) [MeasurableSpace A] : Type _ :=
  Y → {μ : MeasureTheory.Measure A // MeasureTheory.IsProbabilityMeasure μ}

/-- Deterministic decision rule $y \mapsto \delta_{f(y)}$ induced by $f : Y \to A$. -/
noncomputable def DecisionRule.deterministic {Y A : Type*} [MeasurableSpace A] (f : Y → A) :
    DecisionRule Y A := fun y ↦ ⟨Measure.dirac (f y), Measure.dirac.isProbabilityMeasure⟩
@[simp, grind =] theorem DecisionRule.deterministic_val {Y A : Type*} [MeasurableSpace A]
    (f : Y → A) (y : Y) : (DecisionRule.deterministic f y).1 = Measure.dirac (f y) := by rfl

/-- Constant decision rule mapping every observation $y \in Y$ to a fixed probability measure $\mu$
on $A$. -/
def DecisionRule.const {Y A : Type*} [MeasurableSpace A] (μ : MeasureTheory.Measure A)
    [hμ : MeasureTheory.IsProbabilityMeasure μ] : DecisionRule Y A := fun _ ↦ ⟨μ, hμ⟩
@[simp, grind =] theorem DecisionRule.const_val {Y A : Type*} [MeasurableSpace A]
    (μ : MeasureTheory.Measure A) [MeasureTheory.IsProbabilityMeasure μ] (y : Y) :
    (DecisionRule.const μ y).1 = μ := by rfl

/-- When the action space $A$ is nonempty, `DecisionRule Y A` is nonempty. -/
theorem DecisionRule.nonempty (Y A : Type*) [MeasurableSpace A] [Nonempty A] :
    Nonempty (DecisionRule Y A) :=
  let ⟨a₀⟩ := ‹Nonempty A›; ⟨DecisionRule.deterministic fun _ ↦ a₀⟩

/-- Post-processing composition $(P_{A|Z} W)(\cdot \mid y) = \sum_{z \in Z} W_{z, y} P_{A|Z}(\cdot
\mid z)$ of a decision rule on $Z$ with a channel matrix $W \in \mathbb{R}^{Z \times Y}$. -/
noncomputable def DecisionRule.compMatrix {Y Z A : Type*} [Fintype Z] [MeasurableSpace A]
    (rule : DecisionRule Z A) (W : Matrix Z Y ℝ) (hW : IsChannelMatrix W) : DecisionRule Y A :=
  fun y ↦ ⟨∑ z : Z, ENNReal.ofReal (W z y) • (rule z).1, by
    refine ⟨?_⟩
    have hsum : (∑ z : Z, ENNReal.ofReal (W z y) • (rule z).1) Set.univ =
        ∑ z : Z, ENNReal.ofReal (W z y) * (rule z).1 Set.univ := by simp
    have hprob : ∀ z : Z, (rule z).1 Set.univ = 1 := fun z ↦
      @measure_univ _ _ (rule z).1 (rule z).2
    simp only [hsum, hprob, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hW.nonneg z y), hW.col_sum y,
      ENNReal.ofReal_one]⟩
@[simp, grind =] theorem DecisionRule.compMatrix_val {Y Z A : Type*} [Fintype Z]
    [MeasurableSpace A] (rule : DecisionRule Z A) (W : Matrix Z Y ℝ) (hW : IsChannelMatrix W)
    (y : Y) : (rule.compMatrix W hW y).1 = ∑ z : Z, ENNReal.ofReal (W z y) • (rule z).1 := by rfl

/-- Induced group action $(g \circ_\sigma P_{A|Y})(\cdot \mid y) = P_{A|Y}(g^{-1}(\cdot) \mid
\sigma_{g^{-1}}(y))$ on decision rules when $G$ acts measurably on $A$. -/
noncomputable def DecisionRule.act {G Y A : Type*} [Group G] [MulAction G A] [MeasurableSpace A]
    [MeasurableConstSMul G A] (rule : DecisionRule Y A) (σ : GroupActionOn G Y) (g : G) :
    DecisionRule Y A :=
  fun y ↦ ⟨Measure.map (g • ·) (rule (σ.act g⁻¹ y)).1,
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul g).aemeasurable).mpr
      (rule (σ.act g⁻¹ y)).2⟩
@[simp, grind =] theorem DecisionRule.act_val {G Y A : Type*} [Group G] [MulAction G A]
    [MeasurableSpace A] [MeasurableConstSMul G A] (rule : DecisionRule Y A)
    (σ : GroupActionOn G Y) (g : G) (y : Y) :
    (rule.act σ g y).1 = Measure.map (g • ·) (rule (σ.act g⁻¹ y)).1 := by rfl

section DecisionScenarioAPI
variable {Θ : Type*} {X : Type u} {A : Type*}
  [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] (S : DecisionScenario Θ X A)

/-- Nonnegative uniform bound $\max(B, 0)$ on `|S.loss θ a|`. -/
noncomputable def DecisionScenario.lossBound : ℝ := max S.loss_bdd.choose 0

theorem DecisionScenario.lossBound_nonneg : 0 ≤ S.lossBound := by
  dsimp [DecisionScenario.lossBound]; exact le_max_right _ _

theorem DecisionScenario.abs_loss_le_lossBound (θ : Θ) (a : A) : |S.loss θ a| ≤ S.lossBound := by
  dsimp [DecisionScenario.lossBound]; exact (S.loss_bdd.choose_spec θ a).trans (le_max_left _ _)

theorem DecisionScenario.model_le_one (θ : Θ) (x : X) : S.model θ x ≤ 1 := by
  rw [← S.model_sum θ]
  exact Finset.single_le_sum (fun x' _ ↦ S.model_nonneg θ x') (Finset.mem_univ x)

theorem DecisionScenario.measurable_loss_right (θ : Θ) : Measurable (S.loss θ) :=
  S.loss_measurable.of_uncurry_left

/-- Frequentist risk $R(\theta, Q, P_{A|Y}) = \sum_{x, y} P_{X|\vartheta}(x \mid \theta) Q_{y, x}
\int_A l(\theta, a)\, P_{A|Y}(da \mid y)$ at parameter $\theta$. -/
noncomputable def DecisionScenario.risk {Y : Type*} [Fintype Y]
    (θ : Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) : ℝ :=
  ∑ x : X, ∑ y : Y, S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1
theorem DecisionScenario.risk_def {Y : Type*} [Fintype Y]
    (θ : Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.risk θ Q rule = ∑ x : X, ∑ y : Y, S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1 := by
  rfl
@[grind =] theorem DecisionScenario.risk_apply {Y : Type*} [Fintype Y]
    (θ : Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.risk θ Q rule = ∑ x : X, ∑ y : Y, S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1 := by
  rfl

/-- Factored output-first expression for `DecisionScenario.risk`. -/
theorem DecisionScenario.risk_eq_sum_out {Y : Type*} [Fintype Y]
    (θ : Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.risk θ Q rule = ∑ y : Y, (∑ x : X, S.model θ x * Q y x) * ∫ a, S.loss θ a ∂(rule y).1 := by
  rw [DecisionScenario.risk_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm

/-- Bayesian risk $R_{\mathrm{B}}(Q, P_{A|Y}; \lambda) = \int_\Theta R(\theta, Q, P_{A|Y})\,
\lambda(d\theta)$ of a fixed decision rule under prior $\lambda$. -/
noncomputable def DecisionScenario.bayesRiskOfRule {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) : ℝ :=
  ∫ θ, S.risk θ Q rule ∂prior
theorem DecisionScenario.bayesRiskOfRule_def {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.bayesRiskOfRule prior Q rule = ∫ θ, S.risk θ Q rule ∂prior := by rfl
@[grind =] theorem DecisionScenario.bayesRiskOfRule_apply {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.bayesRiskOfRule prior Q rule = ∫ θ, S.risk θ Q rule ∂prior := by rfl

/-- Worst-case risk
$R_{\mathrm{M}}(Q, P_{A|Y}) = \sup_{\theta \in \Theta} R(\theta, Q, P_{A|Y})$. -/
noncomputable def DecisionScenario.worstCaseRisk {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) : ℝ := ⨆ θ : Θ, S.risk θ Q rule
theorem DecisionScenario.worstCaseRisk_def {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.worstCaseRisk Q rule = ⨆ θ : Θ, S.risk θ Q rule := by rfl
@[grind =] theorem DecisionScenario.worstCaseRisk_apply {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.worstCaseRisk Q rule = ⨆ θ : Θ, S.risk θ Q rule := by rfl

/-- Optimal Bayesian risk $R_{\mathrm{B}}^*(Q; \lambda) = \inf_{P_{A|Y}} R_{\mathrm{B}}(Q, P_{A|Y};
\lambda)$ of a channel $Q$. -/
noncomputable def DecisionScenario.optBayesRisk
    (prior : MeasureTheory.Measure Θ) (Q : FiniteChannel X) : ℝ :=
  ⨅ rule : DecisionRule Q.Out A, S.bayesRiskOfRule prior Q.matrix rule
theorem DecisionScenario.optBayesRisk_def
    (prior : MeasureTheory.Measure Θ) (Q : FiniteChannel X) :
    S.optBayesRisk prior Q =
      ⨅ rule : DecisionRule Q.Out A, S.bayesRiskOfRule prior Q.matrix rule := by rfl
@[grind =] theorem DecisionScenario.optBayesRisk_apply
    (prior : MeasureTheory.Measure Θ) (Q : FiniteChannel X) :
    S.optBayesRisk prior Q =
      ⨅ rule : DecisionRule Q.Out A, S.bayesRiskOfRule prior Q.matrix rule := by rfl

/-- Optimal minimax risk $R_{\mathrm{M}}^*(Q) = \inf_{P_{A|Y}} R_{\mathrm{M}}(Q, P_{A|Y})$ of a
channel $Q$. -/
noncomputable def DecisionScenario.optMinimaxRisk (Q : FiniteChannel X) : ℝ :=
  ⨅ rule : DecisionRule Q.Out A, S.worstCaseRisk Q.matrix rule
theorem DecisionScenario.optMinimaxRisk_def (Q : FiniteChannel X) :
    S.optMinimaxRisk Q = ⨅ rule : DecisionRule Q.Out A, S.worstCaseRisk Q.matrix rule := by rfl
@[grind =] theorem DecisionScenario.optMinimaxRisk_apply (Q : FiniteChannel X) :
    S.optMinimaxRisk Q = ⨅ rule : DecisionRule Q.Out A, S.worstCaseRisk Q.matrix rule := by rfl

/-- Optimal Bayesian privacy-utility trade-off $\mathrm{PUT}_{\mathrm{B}}(X, \varepsilon; \lambda) =
\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R_{\mathrm{B}}^*(Q; \lambda)$. -/
noncomputable def DecisionScenario.putBayes (ε : ℝ) (prior : MeasureTheory.Measure Θ) : ℝ :=
  sInf (S.optBayesRisk prior '' epsLDPChannels X ε)
theorem DecisionScenario.putBayes_def (ε : ℝ) (prior : MeasureTheory.Measure Θ) :
    S.putBayes ε prior = sInf (S.optBayesRisk prior '' epsLDPChannels X ε) := by rfl
@[grind =] theorem DecisionScenario.putBayes_apply (ε : ℝ) (prior : MeasureTheory.Measure Θ) :
    S.putBayes ε prior = sInf (S.optBayesRisk prior '' epsLDPChannels X ε) := by rfl

/-- Optimal minimax privacy-utility trade-off $\mathrm{PUT}_{\mathrm{M}}(X, \varepsilon) =
\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R_{\mathrm{M}}^*(Q)$. -/
noncomputable def DecisionScenario.putMinimax (ε : ℝ) : ℝ :=
  sInf (S.optMinimaxRisk '' epsLDPChannels X ε)
theorem DecisionScenario.putMinimax_def (ε : ℝ) :
    S.putMinimax ε = sInf (S.optMinimaxRisk '' epsLDPChannels X ε) := by rfl
@[grind =] theorem DecisionScenario.putMinimax_apply (ε : ℝ) :
    S.putMinimax ε = sInf (S.optMinimaxRisk '' epsLDPChannels X ε) := by rfl

/-- An $\varepsilon$-LDP channel $Q$ is Bayesian-optimal if it attains `S.putBayes ε prior`. -/
def DecisionScenario.IsOptimalBayesLDPChannel (ε : ℝ) (prior : MeasureTheory.Measure Θ)
    (Q : FiniteChannel X) : Prop :=
  Q ∈ epsLDPChannels X ε ∧ S.optBayesRisk prior Q = S.putBayes ε prior
theorem DecisionScenario.isOptimalBayesLDPChannel_def (ε : ℝ) (prior : MeasureTheory.Measure Θ)
    (Q : FiniteChannel X) :
    S.IsOptimalBayesLDPChannel ε prior Q =
      (Q ∈ epsLDPChannels X ε ∧ S.optBayesRisk prior Q = S.putBayes ε prior) := by rfl
@[simp, grind =] theorem DecisionScenario.isOptimalBayesLDPChannel_iff {ε : ℝ}
    {prior : MeasureTheory.Measure Θ} {Q : FiniteChannel X} :
    S.IsOptimalBayesLDPChannel ε prior Q ↔
      Q ∈ epsLDPChannels X ε ∧ S.optBayesRisk prior Q = S.putBayes ε prior := by rfl

/-- An $\varepsilon$-LDP channel $Q$ is minimax-optimal if it attains `S.putMinimax ε`. -/
def DecisionScenario.IsOptimalMinimaxLDPChannel (ε : ℝ) (Q : FiniteChannel X) : Prop :=
  Q ∈ epsLDPChannels X ε ∧ S.optMinimaxRisk Q = S.putMinimax ε
theorem DecisionScenario.isOptimalMinimaxLDPChannel_def (ε : ℝ) (Q : FiniteChannel X) :
    S.IsOptimalMinimaxLDPChannel ε Q =
      (Q ∈ epsLDPChannels X ε ∧ S.optMinimaxRisk Q = S.putMinimax ε) := by rfl
@[simp, grind =] theorem DecisionScenario.isOptimalMinimaxLDPChannel_iff {ε : ℝ}
    {Q : FiniteChannel X} :
    S.IsOptimalMinimaxLDPChannel ε Q ↔
      Q ∈ epsLDPChannels X ε ∧ S.optMinimaxRisk Q = S.putMinimax ε := by rfl

end DecisionScenarioAPI

/-- $G$-invariance of a statistical decision-making scenario under group actions on $\Theta$, $X$,
and $A$: model equivariance $P_{X|\vartheta}(g x \mid g \theta) = P_{X|\vartheta}(x \mid \theta)$
and loss invariance $l(g \theta, g a) = l(\theta, a)$. -/
def DecisionScenario.IsGInvariant {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    (G : Type*) [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    (S : DecisionScenario Θ X A) : Prop :=
  (∀ (g : G) (θ : Θ) (x : X), S.model (g • θ) (g • x) = S.model θ x) ∧
    ∀ (g : G) (θ : Θ) (a : A), S.loss (g • θ) (g • a) = S.loss θ a
theorem DecisionScenario.isGInvariant_def {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    (G : Type*) [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    (S : DecisionScenario Θ X A) :
    S.IsGInvariant G =
      ((∀ (g : G) (θ : Θ) (x : X), S.model (g • θ) (g • x) = S.model θ x) ∧
        ∀ (g : G) (θ : Θ) (a : A), S.loss (g • θ) (g • a) = S.loss θ a) := by rfl
@[simp, grind =] theorem DecisionScenario.isGInvariant_iff {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    {G : Type*} [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    {S : DecisionScenario Θ X A} :
    S.IsGInvariant G ↔
      (∀ (g : G) (θ : Θ) (x : X), S.model (g • θ) (g • x) = S.model θ x) ∧
        ∀ (g : G) (θ : Θ) (a : A), S.loss (g • θ) (g • a) = S.loss θ a := by rfl

/-- A prior measure $\lambda$ on $\Theta$ is $G$-invariant if $\lambda(g B) = \lambda(B)$ for all
$g \in G$ and measurable sets $B \subseteq \Theta$. -/
def IsGInvariantPrior (G : Type*) {Θ : Type*} [Group G] [MulAction G Θ] [MeasurableSpace Θ]
    (prior : MeasureTheory.Measure Θ) : Prop :=
  ∀ (g : G) (B : Set Θ), MeasurableSet B → prior ((g • ·) '' B) = prior B
theorem isGInvariantPrior_def (G : Type*) {Θ : Type*} [Group G] [MulAction G Θ]
    [MeasurableSpace Θ] (prior : MeasureTheory.Measure Θ) :
    IsGInvariantPrior G prior =
      (∀ (g : G) (B : Set Θ), MeasurableSet B → prior ((g • ·) '' B) = prior B) := by rfl
@[simp, grind =] theorem isGInvariantPrior_iff {G : Type*} {Θ : Type*} [Group G] [MulAction G Θ]
    [MeasurableSpace Θ] {prior : MeasureTheory.Measure Θ} :
    IsGInvariantPrior G prior ↔
      ∀ (g : G) (B : Set Θ), MeasurableSet B → prior ((g • ·) '' B) = prior B := by rfl

/-- Under measurable group action on $\Theta$, a $G$-invariant prior satisfies pushforward
invariance `Measure.map (g • ·) prior = prior` for every $g \in G$. -/
theorem IsGInvariantPrior.map_smul_eq {G Θ : Type*} [Group G] [MulAction G Θ]
    [MeasurableSpace Θ] [MeasurableConstSMul G Θ] {prior : MeasureTheory.Measure Θ}
    (hprior : IsGInvariantPrior G prior) (g : G) :
    Measure.map (g • ·) prior = prior := by
  rw [isGInvariantPrior_iff] at hprior
  ext B hB
  rw [Measure.map_apply (measurable_const_smul g) hB]
  have hpre : (g • ·) ⁻¹' B = (g⁻¹ • ·) '' B := by
    ext θ
    exact ⟨fun hθ ↦ ⟨g • θ, hθ, inv_smul_smul g θ⟩, fun ⟨θ', hθ', h⟩ ↦ by simpa [← h] using hθ'⟩
  rw [hpre, hprior g⁻¹ B hB]

/-! ### 7. Integrability, boundedness, post-processing, duality, and equalizer lemmas -/

section DecisionScenarioLemmas
variable {Θ : Type*} {X : Type u} {A : Type*}
  [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] (S : DecisionScenario Θ X A)

/-- For any parameter $\theta \in \Theta$ and finite measure $\mu$ on $A$, `S.loss θ` is Bochner
integrable with respect to $\mu$. -/
theorem DecisionScenario.integrable_loss (θ : Θ) (μ : MeasureTheory.Measure A)
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (S.loss θ) μ :=
  Integrable.of_bound (S.measurable_loss_right θ).aestronglyMeasurable S.lossBound
    (Filter.Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]; exact S.abs_loss_le_lossBound θ a)

private lemma abs_integral_loss_le_of_prob (θ : Θ) (μ : MeasureTheory.Measure A)
    [MeasureTheory.IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ a, |S.loss θ a| ≤ B) : |∫ a, S.loss θ a ∂μ| ≤ B := by
  calc |∫ a, S.loss θ a ∂μ|
      = ‖∫ a, S.loss θ a ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖S.loss θ a‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, B ∂μ := integral_mono (S.integrable_loss θ μ).norm (integrable_const B) fun a ↦ by
        rw [Real.norm_eq_abs]; exact hB a
    _ = B := by simp

/-- Uniform bound on `|S.risk θ Q rule|` for any channel matrix $Q$ given a pointwise loss bound
`B`. -/
theorem DecisionScenario.abs_risk_le_of_bound {Y : Type*} [Fintype Y]
    (θ : Θ) {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) (rule : DecisionRule Y A)
    {B : ℝ} (hB : ∀ a, |S.loss θ a| ≤ B) : |S.risk θ Q rule| ≤ B := by
  rw [DecisionScenario.risk_apply]
  calc |∑ x : X, ∑ y : Y, S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1|
      ≤ ∑ x : X, ∑ y : Y, |S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : X, ∑ y : Y, S.model θ x * Q y x * B := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have := (rule y).2
        have hprod_nn : 0 ≤ S.model θ x * Q y x := mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x)
        rw [abs_mul, abs_of_nonneg hprod_nn]
        exact mul_le_mul_of_nonneg_left (abs_integral_loss_le_of_prob S θ (rule y).1 hB) hprod_nn
    _ = B := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.col_sum, mul_one, S.model_sum, one_mul]

/-- Uniform bound `|S.risk θ Q rule| ≤ S.lossBound` for any channel matrix $Q$. -/
theorem DecisionScenario.abs_risk_le {Y : Type*} [Fintype Y]
    (θ : Θ) {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) (rule : DecisionRule Y A) :
    |S.risk θ Q rule| ≤ S.lossBound :=
  S.abs_risk_le_of_bound θ hQ rule (S.abs_loss_le_lossBound θ)

private lemma abs_risk_le_matrix_sum {Y : Type*} [Fintype Y]
    (θ : Θ) (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    |S.risk θ Q rule| ≤ (∑ x : X, ∑ y : Y, |Q y x|) * S.lossBound := by
  rw [DecisionScenario.risk_apply, Finset.sum_mul]
  calc |∑ x : X, ∑ y : Y, S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1|
      ≤ ∑ x : X, ∑ y : Y, |S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : X, (∑ y : Y, |Q y x|) * S.lossBound := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have := (rule y).2
        rw [abs_mul, abs_mul, abs_of_nonneg (S.model_nonneg θ x)]
        have hm : S.model θ x * |Q y x| ≤ |Q y x| := by
          simpa [one_mul] using
            mul_le_mul_of_nonneg_right (S.model_le_one θ x) (abs_nonneg (Q y x))
        exact mul_le_mul hm
          (abs_integral_loss_le_of_prob S θ (rule y).1 (S.abs_loss_le_lossBound θ))
          (abs_nonneg _) (abs_nonneg _)

/-- Strong measurability of $\theta \mapsto S.\mathrm{risk}(\theta, Q, \mathrm{rule})$. -/
theorem DecisionScenario.stronglyMeasurable_risk {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    StronglyMeasurable (fun θ ↦ S.risk θ Q rule) := by
  have hmeas : ∀ y : Y, StronglyMeasurable (fun θ ↦ ∫ a, S.loss θ a ∂(rule y).1) := fun y ↦ by
    have := (rule y).2
    exact S.loss_measurable.stronglyMeasurable.integral_prod_right (ν := (rule y).1)
  have hterm : ∀ (x : X) (y : Y),
      StronglyMeasurable (fun θ ↦ S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1) :=
    fun x y ↦ ((S.model_measurable x).stronglyMeasurable.mul stronglyMeasurable_const).mul
      (hmeas y)
  have hfn : (fun θ ↦ S.risk θ Q rule) =
      ∑ x : X, ∑ y : Y, fun θ ↦ S.model θ x * Q y x * ∫ a, S.loss θ a ∂(rule y).1 := by
    ext θ; simp [DecisionScenario.risk_apply]
  rw [hfn]
  exact Finset.stronglyMeasurable_sum Finset.univ fun x _ ↦
    Finset.stronglyMeasurable_sum Finset.univ fun y _ ↦ hterm x y

/-- Bochner integrability of $\theta \mapsto S.\mathrm{risk}(\theta, Q, \mathrm{rule})$ with
respect to any finite prior measure $\lambda$ on $\Theta$. -/
theorem DecisionScenario.integrable_risk {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsFiniteMeasure prior]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    MeasureTheory.Integrable (fun θ ↦ S.risk θ Q rule) prior :=
  Integrable.of_bound (S.stronglyMeasurable_risk Q rule).aestronglyMeasurable
    ((∑ x : X, ∑ y : Y, |Q y x|) * S.lossBound)
    (Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]; exact abs_risk_le_matrix_sum S θ Q rule)

/-- For any matrix $Q$ and decision rule `rule`, the parameter risk range is bounded above. -/
theorem DecisionScenario.bddAbove_risk {Y : Type*} [Fintype Y]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    BddAbove (Set.range fun θ ↦ S.risk θ Q rule) := by
  refine ⟨(∑ x : X, ∑ y : Y, |Q y x|) * S.lossBound, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact (le_abs_self _).trans (abs_risk_le_matrix_sum S θ Q rule)

/-- For any finite prior $\lambda$ and matrix $Q$, `bayesRiskOfRule prior Q` is bounded below
across all decision rules. -/
theorem DecisionScenario.bddBelow_bayesRiskOfRule {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsFiniteMeasure prior] (Q : Matrix Y X ℝ) :
    BddBelow (Set.range fun rule : DecisionRule Y A ↦ S.bayesRiskOfRule prior Q rule) := by
  let M : ℝ := (∑ x : X, ∑ y : Y, |Q y x|) * S.lossBound
  refine ⟨-(prior.real Set.univ * M), ?_⟩
  rintro _ ⟨rule, rfl⟩
  dsimp only
  rw [DecisionScenario.bayesRiskOfRule_apply]
  have hle : -(∫ _, M ∂prior) ≤ ∫ θ, S.risk θ Q rule ∂prior := by
    rw [← integral_neg]
    exact integral_mono (integrable_const (-M)) (S.integrable_risk prior Q rule) fun θ ↦
      neg_le_of_abs_le (abs_risk_le_matrix_sum S θ Q rule)
  simpa [integral_const, smul_eq_mul] using hle

/-- For any matrix $Q$, `worstCaseRisk Q` is bounded below across all decision rules. -/
theorem DecisionScenario.bddBelow_worstCaseRisk {Y : Type*} [Fintype Y] (Q : Matrix Y X ℝ) :
    BddBelow (Set.range fun rule : DecisionRule Y A ↦ S.worstCaseRisk Q rule) := by
  let M : ℝ := (∑ x : X, ∑ y : Y, |Q y x|) * S.lossBound
  refine ⟨min (-M) 0, ?_⟩
  rintro _ ⟨rule, rfl⟩
  dsimp only
  rw [DecisionScenario.worstCaseRisk_apply]
  cases isEmpty_or_nonempty Θ with
  | inl _ => simp
  | inr hΘ =>
    obtain ⟨θ₀⟩ := hΘ
    exact (min_le_left _ _).trans <|
      (neg_le_of_abs_le (abs_risk_le_matrix_sum S θ₀ Q rule)).trans
        (le_ciSup (S.bddAbove_risk Q rule) θ₀)

private lemma integral_loss_finset_sum_smul {Z : Type*} (θ : Θ) (rule : DecisionRule Z A)
    {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (s : Finset Z) :
    ∫ a, S.loss θ a ∂(∑ z ∈ s, ENNReal.ofReal (w z) • (rule z).1) =
      ∑ z ∈ s, w z * ∫ a, S.loss θ a ∂(rule z).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z₀ s hz₀ ih =>
    have hfin₁ : IsFiniteMeasure (ENNReal.ofReal (w z₀) • (rule z₀).1) :=
      ⟨by have := (rule z₀).2; simp⟩
    have hfin₂ : IsFiniteMeasure (∑ z ∈ s, ENNReal.ofReal (w z) • (rule z).1) := by
      refine ⟨?_⟩
      have hsum : (∑ z ∈ s, ENNReal.ofReal (w z) • (rule z).1) Set.univ =
          ∑ z ∈ s, ENNReal.ofReal (w z) * (rule z).1 Set.univ := by simp
      rw [hsum]
      exact ENNReal.sum_lt_top.mpr fun z _ ↦ by have := (rule z).2; simp
    rw [Finset.sum_insert hz₀, Finset.sum_insert hz₀,
      integral_add_measure (S.integrable_loss θ _) (S.integrable_loss θ _), ih,
      integral_smul_measure, ENNReal.toReal_ofReal (hw z₀), smul_eq_mul]

/-- Post-processing risk identity $R(\theta, W Q, P_{A|Z}) = R(\theta, Q, P_{A|Z} W)$. -/
theorem DecisionScenario.risk_compMatrix {Y Z : Type*} [Fintype Y] [Fintype Z]
    (θ : Θ) (Q : Matrix Y X ℝ) (W : Matrix Z Y ℝ) (hW : IsChannelMatrix W)
    (rule : DecisionRule Z A) :
    S.risk θ (W * Q) rule = S.risk θ Q (rule.compMatrix W hW) := by
  simp only [DecisionScenario.risk_apply, DecisionRule.compMatrix_val]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinter : ∀ y : Y,
      ∫ a, S.loss θ a ∂(∑ z : Z, ENNReal.ofReal (W z y) • (rule z).1) =
        ∑ z : Z, W z y * ∫ a, S.loss θ a ∂(rule z).1 :=
    fun y ↦ integral_loss_finset_sum_smul S θ rule (fun z ↦ hW.nonneg z y) Finset.univ
  simp_rw [hinter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Direct-sum risk decomposition $R(\theta, \bigoplus_j p_j Q^{(j)}, P_{A|Y}) =
\sum_j p_j R(\theta, Q^{(j)}, P_{A|Y^{(j)}})$. -/
theorem DecisionScenario.risk_directSum {J : Type u} [Fintype J]
    (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1) (Q : J → FiniteChannel X)
    (θ : Θ) (rule : DecisionRule (Σ j : J, (Q j).Out) A) :
    S.risk θ (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule =
      ∑ j : J, p j * S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩) := by
  change S.risk θ (Matrix.of fun (z : Σ j : J, (Q j).Out) x ↦ p z.1 * (Q z.1).matrix z.2 x)
      rule = ∑ j : J, p j * S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩)
  rw [DecisionScenario.risk_apply]
  simp only [Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [DecisionScenario.risk_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- For any probability prior $\lambda$ on $\Theta$, the Bayesian risk of a decision rule is at
most its worst-case risk. -/
theorem DecisionScenario.bayesRiskOfRule_le_worstCaseRisk {Y : Type*} [Fintype Y]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior]
    (Q : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    S.bayesRiskOfRule prior Q rule ≤ S.worstCaseRisk Q rule := by
  rw [DecisionScenario.bayesRiskOfRule_apply, DecisionScenario.worstCaseRisk_apply]
  calc ∫ θ, S.risk θ Q rule ∂prior
      ≤ ∫ _, (⨆ θ : Θ, S.risk θ Q rule) ∂prior :=
        integral_mono (S.integrable_risk prior Q rule) (integrable_const _)
          fun θ ↦ le_ciSup (S.bddAbove_risk Q rule) θ
    _ = ⨆ θ : Θ, S.risk θ Q rule := by simp

/-- Weak minimax duality for channel risks: $R_{\mathrm{B}}^*(Q; \lambda) \le R_{\mathrm{M}}^*(Q)$
for every probability prior $\lambda$. -/
theorem DecisionScenario.optBayesRisk_le_optMinimaxRisk [Nonempty A]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior]
    (Q : FiniteChannel X) :
    S.optBayesRisk prior Q ≤ S.optMinimaxRisk Q := by
  have := DecisionRule.nonempty Q.Out A
  rw [DecisionScenario.optBayesRisk_apply, DecisionScenario.optMinimaxRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  exact (ciInf_le (S.bddBelow_bayesRiskOfRule prior Q.matrix) rule).trans
    (S.bayesRiskOfRule_le_worstCaseRisk prior Q.matrix rule)

/-- Uniform lower bound `-S.lossBound` on `S.optBayesRisk prior '' C` for any probability prior
and channel set $C$. -/
theorem DecisionScenario.bddBelow_optBayesRisk [Nonempty A]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior]
    (C : Set (FiniteChannel X)) : BddBelow (S.optBayesRisk prior '' C) := by
  refine ⟨-S.lossBound, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  have := DecisionRule.nonempty Q.Out A
  rw [DecisionScenario.optBayesRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  rw [DecisionScenario.bayesRiskOfRule_apply]
  have hle : (∫ _, -S.lossBound ∂prior) ≤ ∫ θ, S.risk θ Q.matrix rule ∂prior :=
    integral_mono (integrable_const _) (S.integrable_risk prior Q.matrix rule) fun θ ↦
      neg_le_of_abs_le (S.abs_risk_le θ Q.isChannelMatrix rule)
  simpa using hle

/-- Uniform lower bound `-S.lossBound` on `S.optMinimaxRisk '' C` for any channel set $C$. -/
theorem DecisionScenario.bddBelow_optMinimaxRisk [Nonempty Θ] [Nonempty A]
    (C : Set (FiniteChannel X)) : BddBelow (S.optMinimaxRisk '' C) := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  refine ⟨-S.lossBound, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  have := DecisionRule.nonempty Q.Out A
  rw [DecisionScenario.optMinimaxRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  rw [DecisionScenario.worstCaseRisk_apply]
  exact (neg_le_of_abs_le (S.abs_risk_le θ₀ Q.isChannelMatrix rule)).trans
    (le_ciSup (S.bddAbove_risk Q.matrix rule) θ₀)

/-- Weak minimax duality for optimal privacy-utility trade-offs:
$\mathrm{PUT}_{\mathrm{B}}(X, \varepsilon; \lambda) \le \mathrm{PUT}_{\mathrm{M}}(X, \varepsilon)$
for all $\varepsilon \ge 0$ and probability priors $\lambda$. -/
theorem DecisionScenario.putBayes_le_putMinimax [Nonempty A] {ε : ℝ} (hε : 0 ≤ ε)
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior] :
    S.putBayes ε prior ≤ S.putMinimax ε := by
  rw [DecisionScenario.putBayes_apply, DecisionScenario.putMinimax_apply]
  refine le_csInf ((epsLDPChannels_nonempty ε hε).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact (csInf_le (S.bddBelow_optBayesRisk prior _) ⟨Q, hQ, rfl⟩).trans
    (S.optBayesRisk_le_optMinimaxRisk prior Q)

/-- **Equalizer rule** for minimax risk (Lehmann–Casella, *Theory of Point Estimation*, Cor. 5.1.5;
Berger, *Statistical Decision Theory and Bayesian Analysis*, Sec. 5.3.2): if a decision rule `rule`
attains the optimal Bayesian risk `S.optBayesRisk prior Q` under a probability prior $\lambda$ and
has constant parameter risk $R(\theta, Q, \mathrm{rule}) = c$ across all $\theta \in \Theta$, then
$R_{\mathrm{M}}^*(Q) = R_{\mathrm{B}}^*(Q; \lambda) = c$. -/
theorem DecisionScenario.equalizer_optMinimaxRisk_eq_optBayesRisk [Nonempty A]
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior]
    (Q : FiniteChannel X) (rule : DecisionRule Q.Out A) (c : ℝ)
    (hBayes : S.bayesRiskOfRule prior Q.matrix rule = S.optBayesRisk prior Q)
    (hConst : ∀ θ : Θ, S.risk θ Q.matrix rule = c) :
    S.optMinimaxRisk Q = S.optBayesRisk prior Q ∧ S.optMinimaxRisk Q = c := by
  have : Nonempty Θ := by
    by_contra! h
    exact MeasureTheory.IsProbabilityMeasure.ne_zero prior (Subsingleton.elim _ _)
  have hBayesVal : S.bayesRiskOfRule prior Q.matrix rule = c := by
    rw [DecisionScenario.bayesRiskOfRule_apply]; simp [hConst]
  have hOptB : S.optBayesRisk prior Q = c := hBayes.symm.trans hBayesVal
  have hWC : S.worstCaseRisk Q.matrix rule = c := by
    rw [DecisionScenario.worstCaseRisk_apply]; simp [hConst]
  have hle : S.optMinimaxRisk Q ≤ c := by
    rw [DecisionScenario.optMinimaxRisk_apply]
    exact (ciInf_le (S.bddBelow_worstCaseRisk Q.matrix) rule).trans hWC.le
  have hge : c ≤ S.optMinimaxRisk Q := hOptB ▸ S.optBayesRisk_le_optMinimaxRisk prior Q
  have hEq : S.optMinimaxRisk Q = c := le_antisymm hle hge
  exact ⟨hEq.trans hOptB.symm, hEq⟩

end DecisionScenarioLemmas

/-- Equivariant risk identity $R(\theta, g \circ_\sigma Q, g \circ_\sigma P_{A|Y}) =
R(g^{-1} \theta, Q, P_{A|Y})$ for a $G$-invariant decision scenario. -/
theorem DecisionScenario.risk_actMatrix {G Θ : Type*} {X : Type u} {A Y : Type*}
    [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [MeasurableConstSMul G A] [Fintype Y]
    {S : DecisionScenario Θ X A} (hS : S.IsGInvariant G)
    (θ : Θ) (Q : Matrix Y X ℝ) (σ : GroupActionOn G Y) (g : G) (rule : DecisionRule Y A) :
    S.risk θ (actMatrix σ g Q) (rule.act σ g) = S.risk (g⁻¹ • θ) Q rule := by
  rcases DecisionScenario.isGInvariant_iff.mp hS with ⟨hmodel, hloss⟩
  simp only [DecisionScenario.risk_apply, actMatrix_apply, DecisionRule.act_val]
  have hint : ∀ y : Y,
      ∫ a, S.loss θ a ∂Measure.map (g • ·) (rule y).1 = ∫ a, S.loss θ (g • a) ∂(rule y).1 :=
    fun y ↦ integral_map_of_stronglyMeasurable (measurable_const_smul g)
      (S.measurable_loss_right θ).stronglyMeasurable
  simp_rw [hint]
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← (σ.equiv g).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [MulAction.toPerm_apply, GroupActionOn.equiv_apply, inv_smul_smul, σ.act_inv_self]
  have hm := hmodel g (g⁻¹ • θ) x
  have hl : ∀ a : A, S.loss θ (g • a) = S.loss (g⁻¹ • θ) a := fun a ↦ by
    simpa [smul_inv_smul] using hloss g (g⁻¹ • θ) a
  simp only [smul_inv_smul] at hm
  simp_rw [hm, hl]

end Papers.arxiv_2605_02319

end
