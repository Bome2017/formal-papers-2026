module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Problem Model, Finite-State Detectors, and Minimax Risk

This module formalizes the mathematical model for memory-constrained adversarial binary hypothesis
testing on a finite alphabet $\mathcal{X}$ under standard Lean axioms.

## Main declarations
* `probSimplex`, `IsHypothesisSet`: the probability simplex $\Delta(\mathcal{X})$ (bridged to
  `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex ℝ X`) and non-empty closed convex
  hypothesis sets $\mathcal{P}_0, \mathcal{P}_1 \subseteq \Delta(\mathcal{X})$.
* `distExpect`, `ennrealExpect`, `distSetProb`: real and `[0, ∞]`-valued expectations
  $\mathbb{E}_p[f(X)]$ and event probabilities $p(A)$.
* `Detector`, `History`, `AdvStrategy`, `constAdvStrategy`, `trajectoryProb`, `stateProb`,
  `stepErrorProb`, `cesaroStateProb`, `cesaroErrorProb`, `branchAsymptoticError`,
  `asymptoticErrorProb`, `detectorRisk`, `minimaxRisk`, `errorExponent`, `realErrorExponent`:
  randomized $S$-state FSM detectors, history-dependent adversarial strategies, trajectory laws,
  Cesàro error probabilities, asymptotic error $P_e(\pi, \hat{H}; \mathcal{A})$, minimax risk
  $P_e^*(S)$, and extended-real / real error exponents $\Gamma(\mathcal{P}_0, \mathcal{P}_1)$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section II (`\label{sec:prelims}`, lines 113–138): `probSimplex`, `IsHypothesisSet`,
    `Detector`, `History`, `AdvStrategy`, `trajectoryProb`, `stateProb`, `stepErrorProb`,
    `cesaroErrorProb`, `branchAsymptoticError`, `asymptoticErrorProb`, `detectorRisk`,
    `minimaxRisk`, `errorExponent` and `realErrorExponent`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Probability Simplex, Hypothesis Sets, and Expectations -/

/-- The probability simplex `Δ(X)` of probability distributions on a finite alphabet `X`, defined
via the canonical `ProbabilityTheory.IsProbDist` predicate. -/
@[expose]
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {p | IsProbDist p}

theorem probSimplex_def (X : Type*) [Fintype X] : probSimplex X = {p | IsProbDist p} := by rfl

@[simp]
theorem mem_probSimplex_iff {X : Type*} [Fintype X] {p : X → ℝ} :
    p ∈ probSimplex X ↔ IsProbDist p := by rfl

/-- `probSimplex X` coincides with the weight image of `Convexity.StdSimplex ℝ X`. -/
theorem probSimplex_eq_range_stdSimplex (X : Type*) [Fintype X] :
    probSimplex X = Set.range (fun t : Convexity.StdSimplex ℝ X ↦ (t.weights : X → ℝ)) := by
  ext p
  exact isProbDist_iff_mem_stdSimplex

/-- The probability simplex `Δ(X)` on a finite alphabet `X` is a closed subset of `X → ℝ`. -/
theorem isClosed_probSimplex (X : Type*) [Fintype X] : IsClosed (probSimplex X) := by
  have h_eq : probSimplex X = (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x, p x = 1} := by
    ext p
    simp [probSimplex, isProbDist_iff]
  rw [h_eq]
  exact IsClosed.inter (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x))
    (isClosed_eq (continuous_finsetSum univ fun x _ ↦ continuous_apply x) continuous_const)

/-- The probability simplex `Δ(X)` on a finite alphabet `X` is compact. -/
theorem isCompact_probSimplex (X : Type*) [Fintype X] : IsCompact (probSimplex X) :=
  (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_probSimplex X) fun _ hp x _ ↦ ⟨hp.nonneg x, hp.le_one x⟩

/-- The probability simplex `Δ(X)` on a finite alphabet `X` is convex over `ℝ`. -/
theorem convex_probSimplex (X : Type*) [Fintype X] : Convex ℝ (probSimplex X) := by
  rw [probSimplex_eq_range_stdSimplex]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ X

/-- On a non-empty finite alphabet `X`, the uniform distribution `(card X)⁻¹` lies in `Δ(X)` and is
strictly positive everywhere. -/
theorem uniformDist_mem_probSimplex {X : Type*} [Fintype X] [Nonempty X] :
    (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ∈ probSimplex X ∧
      ∀ x : X, 0 < (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) x := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩, fun _ ↦ inv_pos.mpr hcard⟩
  simp

/-- A hypothesis set `P ⊆ Δ(X)` is a non-empty, closed, convex set of probability distributions on
`X`. -/
def IsHypothesisSet {X : Type*} [Fintype X] (P : Set (X → ℝ)) : Prop :=
  P.Nonempty ∧ IsClosed P ∧ Convex ℝ P ∧ P ⊆ probSimplex X

theorem isHypothesisSet_def {X : Type*} [Fintype X] (P : Set (X → ℝ)) :
    IsHypothesisSet P = (P.Nonempty ∧ IsClosed P ∧ Convex ℝ P ∧ P ⊆ probSimplex X) := by rfl

@[simp]
theorem isHypothesisSet_iff {X : Type*} [Fintype X] {P : Set (X → ℝ)} :
    IsHypothesisSet P ↔ P.Nonempty ∧ IsClosed P ∧ Convex ℝ P ∧ P ⊆ probSimplex X := by rfl

/-- A hypothesis set is non-empty. -/
theorem IsHypothesisSet.nonempty {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : P.Nonempty := hP.1

/-- A hypothesis set is topologically closed. -/
theorem IsHypothesisSet.isClosed {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : IsClosed P := hP.2.1

/-- A hypothesis set is convex over `ℝ`. -/
theorem IsHypothesisSet.convex {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : Convex ℝ P := hP.2.2.1

/-- A hypothesis set is contained in the probability simplex `Δ(X)`. -/
theorem IsHypothesisSet.subset_probSimplex {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : P ⊆ probSimplex X := hP.2.2.2

/-- Every element of a hypothesis set is a probability distribution. -/
theorem IsHypothesisSet.isProbDist {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) {p : X → ℝ} (hp : p ∈ P) : IsProbDist p := hP.2.2.2 hp

/-- Any alphabet `X` admitting a hypothesis set is non-empty. -/
theorem IsHypothesisSet.nonempty_alphabet {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : Nonempty X :=
  let ⟨_, hp⟩ := hP.nonempty
  (hP.isProbDist hp).nonempty

/-- Every hypothesis set `P ⊆ Δ(X)` on a finite alphabet `X` is compact. -/
theorem IsHypothesisSet.isCompact {X : Type*} [Fintype X] {P : Set (X → ℝ)}
    (hP : IsHypothesisSet P) : IsCompact P :=
  (isCompact_probSimplex X).of_isClosed_subset hP.isClosed hP.subset_probSimplex

/-- Every singleton `{p}` of a probability distribution `p` is a hypothesis set. -/
theorem isHypothesisSet_singleton {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    IsHypothesisSet ({p} : Set (X → ℝ)) :=
  ⟨⟨p, rfl⟩, isClosed_singleton, convex_singleton p, Set.singleton_subset_iff.mpr hp⟩

/-- The real-valued expectation `𝔼_p[f(X)] = ∑ x, p x * f x` of `f : X → ℝ` under `p : X → ℝ`. -/
def distExpect {X : Type*} [Fintype X] (p f : X → ℝ) : ℝ := ∑ x, p x * f x

theorem distExpect_def {X : Type*} [Fintype X] (p f : X → ℝ) :
    distExpect p f = ∑ x, p x * f x := by rfl

@[simp]
theorem distExpect_zero {X : Type*} [Fintype X] (p : X → ℝ) : distExpect p 0 = 0 := by
  simp [distExpect]

@[simp]
theorem distExpect_zero_left {X : Type*} [Fintype X] (f : X → ℝ) : distExpect 0 f = 0 := by
  simp [distExpect]

/-- The expectation of a constant function under a probability distribution `p` equals `c`. -/
theorem distExpect_const {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (c : ℝ) :
    distExpect p (fun _ ↦ c) = c := by
  simp [distExpect, ← sum_mul, hp.sum_eq_one]

/-- Linearity of `distExpect` in the test function (`f + g`). -/
theorem distExpect_add {X : Type*} [Fintype X] (p f g : X → ℝ) :
    distExpect p (f + g) = distExpect p f + distExpect p g := by
  simp only [distExpect, Pi.add_apply, mul_add, sum_add_distrib]

/-- Linearity of `distExpect` in the test function (`f - g`). -/
theorem distExpect_sub {X : Type*} [Fintype X] (p f g : X → ℝ) :
    distExpect p (f - g) = distExpect p f - distExpect p g := by
  simp only [distExpect, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Scalar multiplication in the test-function argument of `distExpect`. -/
theorem distExpect_smul {X : Type*} [Fintype X] (p : X → ℝ) (c : ℝ) (f : X → ℝ) :
    distExpect p (c • f) = c * distExpect p f := by
  simp only [distExpect, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]

/-- Scalar multiplication in the distribution argument of `distExpect`. -/
theorem distExpect_smul_left {X : Type*} [Fintype X] (c : ℝ) (p f : X → ℝ) :
    distExpect (c • p) f = c * distExpect p f := by
  simp only [distExpect, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

/-- Addition in the distribution argument of `distExpect`. -/
theorem distExpect_add_left {X : Type*} [Fintype X] (p q f : X → ℝ) :
    distExpect (p + q) f = distExpect p f + distExpect q f := by
  simp only [distExpect, Pi.add_apply, add_mul, sum_add_distrib]

/-- Non-negativity of `distExpect` for non-negative `p` and `f`. -/
theorem distExpect_nonneg {X : Type*} [Fintype X] {p f : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ distExpect p f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hp x) (hf x)

/-- Monotonicity of `distExpect` in the test function for non-negative `p`. -/
theorem distExpect_mono {X : Type*} [Fintype X] {p f g : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hfg : ∀ x, f x ≤ g x) : distExpect p f ≤ distExpect p g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hp x)

/-- If `f x ≤ c` for all `x` and `p` is a probability distribution, then `distExpect p f ≤ c`. -/
theorem distExpect_le_of_le_const {X : Type*} [Fintype X] {p f : X → ℝ} {c : ℝ}
    (hp : IsProbDist p) (hf : ∀ x, f x ≤ c) : distExpect p f ≤ c :=
  (distExpect_mono hp.nonneg hf).trans (distExpect_const hp c).le

/-- If `c ≤ f x` for all `x` and `p` is a probability distribution, then `c ≤ distExpect p f`. -/
theorem const_le_distExpect_of_const_le {X : Type*} [Fintype X] {p f : X → ℝ} {c : ℝ}
    (hp : IsProbDist p) (hf : ∀ x, c ≤ f x) : c ≤ distExpect p f :=
  (distExpect_const hp c).symm.le.trans (distExpect_mono hp.nonneg hf)

/-- For any fixed `f : X → ℝ`, the map `p ↦ distExpect p f` is continuous. -/
theorem continuous_distExpect_left {X : Type*} [Fintype X] (f : X → ℝ) :
    Continuous fun p : X → ℝ ↦ distExpect p f :=
  continuous_finsetSum univ fun x _ ↦ (continuous_apply x).mul continuous_const

/-- For any fixed `p : X → ℝ`, the map `f ↦ distExpect p f` is continuous. -/
theorem continuous_distExpect_right {X : Type*} [Fintype X] (p : X → ℝ) :
    Continuous fun f : X → ℝ ↦ distExpect p f :=
  continuous_finsetSum univ fun x _ ↦ continuous_const.mul (continuous_apply x)

/-- Extended-nonnegative expectation `𝔼_p[f(X)] ∈ ℝ≥0∞` given by `ENNReal.ofReal (distExpect p f)`.
-/
noncomputable def ennrealExpect {X : Type*} [Fintype X] (p f : X → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (distExpect p f)

theorem ennrealExpect_def {X : Type*} [Fintype X] (p f : X → ℝ) :
    ennrealExpect p f = ENNReal.ofReal (distExpect p f) := by rfl

@[simp]
theorem ennrealExpect_ne_top {X : Type*} [Fintype X] (p f : X → ℝ) :
    ennrealExpect p f ≠ ⊤ := ENNReal.ofReal_ne_top

@[simp]
theorem ennrealExpect_zero {X : Type*} [Fintype X] (p : X → ℝ) : ennrealExpect p 0 = 0 := by
  simp [ennrealExpect]

/-- Constant test functions have `ennrealExpect` equal to `ENNReal.ofReal c` under a probability
distribution. -/
theorem ennrealExpect_const {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) {c : ℝ} :
    ennrealExpect p (fun _ ↦ c) = ENNReal.ofReal c := by
  simp [ennrealExpect, distExpect_const hp]

/-- When `p, f ≥ 0`, `ennrealExpect p f` equals `∑ x, ENNReal.ofReal (p x) * ENNReal.ofReal (f x)`.
-/
theorem ennrealExpect_eq_sum {X : Type*} [Fintype X] {p f : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) :
    ennrealExpect p f = ∑ x, ENNReal.ofReal (p x) * ENNReal.ofReal (f x) := by
  rw [ennrealExpect_def, distExpect_def,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hp x) (hf x)]
  exact sum_congr rfl fun x _ ↦ ENNReal.ofReal_mul (hp x)

/-- Scalar multiplication in the test-function argument of `ennrealExpect` for `c ≥ 0`. -/
theorem ennrealExpect_smul {X : Type*} [Fintype X] (p : X → ℝ) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    ennrealExpect p (c • f) = ENNReal.ofReal c * ennrealExpect p f := by
  rw [ennrealExpect_def, distExpect_smul, ENNReal.ofReal_mul hc, ← ennrealExpect_def]

/-- The probability `p(A) = ℙ_{X ∼ p}[X ∈ A] = ∑_{x ∈ A} p(x)` of an event `A : Set X`. -/
noncomputable def distSetProb {X : Type*} [Fintype X] (p : X → ℝ) (A : Set X) : ℝ := by
  classical exact ∑ x, if x ∈ A then p x else 0

theorem distSetProb_def {X : Type*} [Fintype X] (p : X → ℝ) (A : Set X)
    [DecidablePred (· ∈ A)] : distSetProb p A = ∑ x, if x ∈ A then p x else 0 := by
  unfold distSetProb
  congr 1; ext x; split_ifs <;> rfl

/-- Event probability equals expectation of the `{0, 1}`-indicator of `A`. -/
theorem distSetProb_eq_distExpect_indicator {X : Type*} [Fintype X] (p : X → ℝ) (A : Set X) :
    distSetProb p A = distExpect p (A.indicator 1) := by
  classical
  rw [distSetProb_def, distExpect_def]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

/-- The event probability `distSetProb p A` is non-negative when `p` is non-negative. -/
theorem distSetProb_nonneg {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (A : Set X) :
    0 ≤ distSetProb p A := by
  classical
  rw [distSetProb_def]
  refine sum_nonneg fun x _ ↦ ?_
  split_ifs
  exacts [hp x, le_rfl]

/-- Event probability is monotone in the set `A` when `p` is non-negative. -/
theorem distSetProb_mono {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {A B : Set X}
    (hAB : A ⊆ B) : distSetProb p A ≤ distSetProb p B := by
  classical
  rw [distSetProb_def, distSetProb_def]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hxA : x ∈ A
  · have hxB : x ∈ B := hAB hxA
    simp [hxA, hxB]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB, hp x]

@[simp]
theorem distSetProb_empty {X : Type*} [Fintype X] (p : X → ℝ) : distSetProb p ∅ = 0 := by
  classical rw [distSetProb_def]; simp

/-- The probability of `Set.univ` under a probability distribution equals `1`. -/
theorem distSetProb_univ {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    distSetProb p Set.univ = 1 := by
  classical rw [distSetProb_def]; simp [hp.sum_eq_one]

@[simp]
theorem distSetProb_singleton {X : Type*} [Fintype X] (p : X → ℝ) (x : X) :
    distSetProb p {x} = p x := by
  classical rw [distSetProb_def]; simp

/-- For any event `A : Set X` and probability distribution `p`, `p(A) + p(Aᶜ) = 1`. -/
theorem distSetProb_add_compl {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (A : Set X) :
    distSetProb p A + distSetProb p Aᶜ = 1 := by
  classical
  rw [distSetProb_def, distSetProb_def, ← sum_add_distrib, ← hp.sum_eq_one]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

/-- Under a probability distribution `p`, `distSetProb p Aᶜ = 1 - distSetProb p A`. -/
theorem distSetProb_compl {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (A : Set X) :
    distSetProb p Aᶜ = 1 - distSetProb p A := by
  linarith [distSetProb_add_compl hp A]

/-! ### Section 2: FSM Detector, Adversarial Strategy, Trajectory Law, and Minimax Risk -/

/-- Randomized time-invariant `S`-state FSM detector `(π, Ĥ, R₀)` with input alphabet `X`. -/
structure Detector (S : ℕ) (X : Type*) where
  /-- Transition probability kernel `π(t | s, x)` written as `trans s x t`. -/
  trans : Fin S → X → Fin S → ℝ
  /-- Transition probabilities are non-negative. -/
  trans_nonneg : ∀ s x t, 0 ≤ trans s x t
  /-- Transition probabilities over `t` sum to `1` for each state `s` and observation `x`. -/
  trans_sum_eq_one : ∀ s x, ∑ t : Fin S, trans s x t = 1
  /-- Binary decision rule `Ĥ : [S] → {0, 1}`. -/
  decide : Fin S → Fin 2
  /-- Initial detector state `R₀ ∈ [S]`. -/
  init : Fin S

/-- An `S`-state detector requires at least one state (`0 < S`), witnessed by its initial state. -/
theorem Detector.pos {S : ℕ} {X : Type*} (D : Detector S X) : 0 < S := D.init.pos

/-- A sample-and-state trajectory history `(X₁ⁿ, R₀ⁿ) ∈ Xⁿ × [S]ⁿ⁺¹` of length `n`. -/
abbrev History (S : ℕ) (X : Type*) (n : ℕ) : Type _ := (Fin n → X) × (Fin (n + 1) → Fin S)

/-- Prefix truncation of a history of length `n + 1` to its prefix of length `n`. -/
def historyInit {S : ℕ} {X : Type*} {n : ℕ} (h : History S X (n + 1)) : History S X n :=
  (fun i ↦ h.1 i.castSucc, fun i ↦ h.2 i.castSucc)

/-- Extension of a history `h₀` of length `n` by one new sample `x` and one new state `t`. -/
def historySnoc {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X) (t : Fin S) :
    History S X (n + 1) :=
  (Fin.snoc h₀.1 x, Fin.snoc h₀.2 t)

@[simp]
theorem historyInit_historySnoc {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X)
    (t : Fin S) : historyInit (historySnoc h₀ x t) = h₀ := by
  ext i <;> simp [historyInit, historySnoc]

@[simp]
theorem historySnoc_fst_last {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X)
    (t : Fin S) : (historySnoc h₀ x t).1 (Fin.last n) = x := by
  simp [historySnoc]

@[simp]
theorem historySnoc_snd_last {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X)
    (t : Fin S) : (historySnoc h₀ x t).2 (Fin.last (n + 1)) = t := by
  simp [historySnoc]

/-- The penultimate state in `historySnoc h₀ x t` equals the final state of `h₀`. -/
theorem historySnoc_snd_castSucc_last {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X)
    (t : Fin S) : (historySnoc h₀ x t).2 (Fin.castSucc (Fin.last n)) = h₀.2 (Fin.last n) := by
  simp [historySnoc]

@[simp]
theorem historySnoc_snd_castSucc {S : ℕ} {X : Type*} {n : ℕ} (h₀ : History S X n) (x : X)
    (t : Fin S) (i : Fin (n + 1)) : (historySnoc h₀ x t).2 i.castSucc = h₀.2 i := by
  simp [historySnoc]

/-- Equivalence between histories of length `n + 1` and triples `(h₀, x, t)`. -/
def historySuccEquiv (S : ℕ) (X : Type*) (n : ℕ) :
    (History S X n × X × Fin S) ≃ History S X (n + 1) where
  toFun p := historySnoc p.1 p.2.1 p.2.2
  invFun h := (historyInit h, h.1 (Fin.last n), h.2 (Fin.last (n + 1)))
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv := fun ⟨xs, rs⟩ ↦ Prod.ext (Fin.snoc_init_self xs) (Fin.snoc_init_self rs)

@[simp]
theorem historySuccEquiv_apply (S : ℕ) (X : Type*) (n : ℕ) (p : History S X n × X × Fin S) :
    historySuccEquiv S X n p = historySnoc p.1 p.2.1 p.2.2 := by rfl

/-- History-dependent adversarial strategy choosing `p_{n+1} ∈ P` from `History S X n`. -/
structure AdvStrategy (S : ℕ) (X : Type*) (P : Set (X → ℝ)) where
  /-- Choice of sample distribution at step `n + 1` given the history of length `n`. -/
  chooseDist : ∀ n : ℕ, History S X n → X → ℝ
  /-- Every chosen distribution belongs to the hypothesis set `P`. -/
  chooseDist_mem : ∀ n h, chooseDist n h ∈ P

/-- The stationary (memoryless i.i.d.) adversarial strategy always choosing `p ∈ P`. -/
def constAdvStrategy (S : ℕ) {X : Type*} {P : Set (X → ℝ)} (p : X → ℝ) (hp : p ∈ P) :
    AdvStrategy S X P :=
  ⟨fun _ _ ↦ p, fun _ _ ↦ hp⟩

@[simp]
theorem constAdvStrategy_chooseDist (S : ℕ) {X : Type*} {P : Set (X → ℝ)} (p : X → ℝ) (hp : p ∈ P)
    (n : ℕ) (h : History S X n) : (constAdvStrategy S p hp).chooseDist n h = p := by rfl

/-- Exact joint probability `ℙ^{π, 𝒜}[X₁ⁿ = h.1, R₀ⁿ = h.2]` of a trajectory `h` of length `n`. -/
def trajectoryProb {S : ℕ} {X : Type*} (D : Detector S X) {P : Set (X → ℝ)} (A : AdvStrategy S X P)
    : ∀ n : ℕ, History S X n → ℝ
  | 0, h => if h.2 0 = D.init then 1 else 0
  | n + 1, h =>
      trajectoryProb D A n (historyInit h) * A.chooseDist n (historyInit h) (h.1 (Fin.last n)) *
        D.trans (h.2 (Fin.castSucc (Fin.last n))) (h.1 (Fin.last n)) (h.2 (Fin.last (n + 1)))

@[simp]
theorem trajectoryProb_zero {S : ℕ} {X : Type*} (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (h : History S X 0) :
    trajectoryProb D A 0 h = if h.2 0 = D.init then 1 else 0 := by rfl

/-- One-step Markov recursion for `trajectoryProb` at length `n + 1`. -/
theorem trajectoryProb_succ {S : ℕ} {X : Type*} (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (h : History S X (n + 1)) :
    trajectoryProb D A (n + 1) h =
      trajectoryProb D A n (historyInit h) * A.chooseDist n (historyInit h) (h.1 (Fin.last n)) *
        D.trans (h.2 (Fin.castSucc (Fin.last n))) (h.1 (Fin.last n)) (h.2 (Fin.last (n + 1))) := by
  rfl

@[simp]
theorem trajectoryProb_historySnoc {S : ℕ} {X : Type*} (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (h₀ : History S X n) (x : X) (t : Fin S) :
    trajectoryProb D A (n + 1) (historySnoc h₀ x t) =
      trajectoryProb D A n h₀ * A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t := by
  simp [trajectoryProb_succ]

/-- When `P ⊆ Δ(X)`, `trajectoryProb` is non-negative for all histories. -/
theorem trajectoryProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) :
    ∀ n (h : History S X n), 0 ≤ trajectoryProb D A n h
  | 0, h => by rw [trajectoryProb_zero]; split_ifs <;> norm_num
  | n + 1, h => by
      rw [trajectoryProb_succ]
      have hp : IsProbDist (A.chooseDist n (historyInit h)) :=
        hP (A.chooseDist_mem n (historyInit h))
      exact mul_nonneg (mul_nonneg (trajectoryProb_nonneg D hP A n (historyInit h)) (hp.nonneg _))
        (D.trans_nonneg _ _ _)

/-- Summing `trajectoryProb` at step `n + 1` over `x : X` and `t : Fin S` recovers step `n`. -/
theorem sum_trajectoryProb_step {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ)
    (h₀ : History S X n) :
    (∑ x : X, ∑ t : Fin S, trajectoryProb D A (n + 1) (historySnoc h₀ x t)) =
      trajectoryProb D A n h₀ := by
  have hp : IsProbDist (A.chooseDist n h₀) := hP (A.chooseDist_mem n h₀)
  calc
    (∑ x : X, ∑ t : Fin S, trajectoryProb D A (n + 1) (historySnoc h₀ x t))
      = ∑ x : X, (trajectoryProb D A n h₀ * A.chooseDist n h₀ x) *
          (∑ t : Fin S, D.trans (h₀.2 (Fin.last n)) x t) :=
        sum_congr rfl fun x _ ↦ by simp only [trajectoryProb_historySnoc, ← mul_sum]
    _ = trajectoryProb D A n h₀ * (∑ x : X, A.chooseDist n h₀ x) := by
        simp only [D.trans_sum_eq_one, mul_one, ← mul_sum]
    _ = trajectoryProb D A n h₀ := by rw [hp.sum_eq_one, mul_one]

/-- At any horizon `n`, trajectory probabilities over all histories of length `n` sum to `1`. -/
theorem sum_trajectoryProb_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) :
    ∀ n : ℕ, (∑ h : History S X n, trajectoryProb D A n h) = 1
  | 0 => by
      let e : History S X 0 ≃ Fin S :=
        ⟨fun h ↦ h.2 0, fun s ↦ (Fin.elim0, fun _ ↦ s), fun ⟨_, _⟩ ↦
          Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
      rw [← Equiv.sum_comp e.symm]; simp [e]
  | n + 1 => by
      rw [← Equiv.sum_comp (historySuccEquiv S X n), Fintype.sum_prod_type]
      refine (sum_congr rfl fun h₀ _ ↦ Fintype.sum_prod_type _).trans ?_
      simp only [historySuccEquiv_apply, sum_trajectoryProb_step D hP A n]
      exact sum_trajectoryProb_eq_one D hP A n

/-- The marginal probability `ℙ^{π, 𝒜}[Rₙ = s]` that the detector is in state `s` at time `n`. -/
def stateProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) : ℝ :=
  ∑ h : History S X n, if h.2 (Fin.last n) = s then trajectoryProb D A n h else 0

theorem stateProb_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    stateProb D A n s =
      ∑ h : History S X n, if h.2 (Fin.last n) = s then trajectoryProb D A n h else 0 := by rfl

@[simp]
theorem stateProb_zero {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (t : Fin S) :
    stateProb D A 0 t = if t = D.init then 1 else 0 := by
  rw [stateProb_def]
  let e : History S X 0 ≃ Fin S :=
    ⟨fun h ↦ h.2 0, fun s ↦ (Fin.elim0, fun _ ↦ s), fun ⟨_, _⟩ ↦
      Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.last_zero, trajectoryProb_zero]
  by_cases ht : t = D.init
  · subst ht; simp
  · simp [ht]

/-- State occupation probabilities are non-negative. -/
theorem stateProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    0 ≤ stateProb D A n s := by
  rw [stateProb_def]
  refine sum_nonneg fun h _ ↦ ?_
  split_ifs
  exacts [trajectoryProb_nonneg D hP A n h, le_rfl]

/-- At each time step `n`, the state occupation probabilities over `s : Fin S` sum to `1`. -/
theorem sum_stateProb_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) :
    (∑ s : Fin S, stateProb D A n s) = 1 := by
  simp only [stateProb_def]; rw [sum_comm]
  exact (sum_congr rfl fun h _ ↦ by simp).trans (sum_trajectoryProb_eq_one D hP A n)

/-- Every state occupation probability is at most `1`. -/
theorem stateProb_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    stateProb D A n s ≤ 1 := by
  rw [← sum_stateProb_eq_one D hP A n]
  exact single_le_sum (fun t _ ↦ stateProb_nonneg D hP A n t) (mem_univ s)

/-- Under `constAdvStrategy S p hp`, state probabilities evolve as a homogeneous Markov chain. -/
theorem stateProb_constAdvStrategy_succ {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (p : X → ℝ) (hp : p ∈ P) (n : ℕ) (t : Fin S) :
    stateProb D (constAdvStrategy S p hp) (n + 1) t =
      ∑ s : Fin S, stateProb D (constAdvStrategy S p hp) n s *
        (∑ x : X, p x * D.trans s x t) := by
  rw [stateProb_def, ← Equiv.sum_comp (historySuccEquiv S X n), Fintype.sum_prod_type]
  refine (sum_congr rfl fun h₀ _ ↦ Fintype.sum_prod_type _).trans ?_
  simp only [historySuccEquiv_apply, historySnoc_snd_last,
    trajectoryProb_historySnoc, constAdvStrategy_chooseDist]
  have h_lhs :
      (∑ h₀ : History S X n, ∑ x : X, ∑ t' : Fin S, if t' = t then
          trajectoryProb D (constAdvStrategy S p hp) n h₀ * p x * D.trans (h₀.2 (Fin.last n)) x t'
        else 0) = ∑ h₀ : History S X n, trajectoryProb D (constAdvStrategy S p hp) n h₀ *
          (∑ x : X, p x * D.trans (h₀.2 (Fin.last n)) x t) :=
    sum_congr rfl fun h₀ _ ↦ by simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_assoc, ← mul_sum]
  rw [h_lhs]; symm; simp only [stateProb_def, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun h₀ _ ↦ by simp

/-- The instantaneous error probability `ℙ_{H=hyp}^{π, 𝒜}[Ĥ(Rₙ) ≠ hyp]` at time step `n`. -/
def stepErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) : ℝ :=
  ∑ s : Fin S, if D.decide s ≠ hyp then stateProb D A n s else 0

theorem stepErrorProb_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    stepErrorProb D A hyp n =
      ∑ s : Fin S, if D.decide s ≠ hyp then stateProb D A n s else 0 := by rfl

/-- Instantaneous error probability is non-negative. -/
theorem stepErrorProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    0 ≤ stepErrorProb D A hyp n := by
  rw [stepErrorProb_def]
  refine sum_nonneg fun s _ ↦ ?_
  split_ifs
  exacts [stateProb_nonneg D hP A n s, le_rfl]

/-- Instantaneous error probability is at most `1`. -/
theorem stepErrorProb_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    stepErrorProb D A hyp n ≤ 1 := by
  rw [stepErrorProb_def, ← sum_stateProb_eq_one D hP A n]
  refine sum_le_sum fun s _ ↦ ?_
  split_ifs
  exacts [le_rfl, stateProb_nonneg D hP A n s]

/-- The Cesàro average state occupation probability `(1 / n) ∑_{i=1}^n ℙ^{π, 𝒜}[Rᵢ = s]`. -/
noncomputable def cesaroStateProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, stateProb D A i s

theorem cesaroStateProb_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    cesaroStateProb D A n s = (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, stateProb D A i s := by rfl

/-- Cesàro average state occupation probability is non-negative. -/
theorem cesaroStateProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    0 ≤ cesaroStateProb D A n s :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ stateProb_nonneg D hP A i s)

/-- For `1 ≤ n`, the Cesàro average state occupation probabilities over `s : Fin S` sum to `1`. -/
theorem sum_cesaroStateProb_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) {n : ℕ} (hn : 1 ≤ n) :
    (∑ s : Fin S, cesaroStateProb D A n s) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cesaroStateProb_def, ← mul_sum]; rw [sum_comm]
  simp only [sum_stateProb_eq_one D hP A, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hn_ne

/-- Every Cesàro average state occupation probability is at most `1`. -/
theorem cesaroStateProb_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    cesaroStateProb D A n s ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [cesaroStateProb_def]
  · rw [← sum_cesaroStateProb_eq_one D hP A (Nat.one_le_iff_ne_zero.mpr hn)]
    exact single_le_sum (fun t _ ↦ cesaroStateProb_nonneg D hP A n t) (mem_univ s)

/-- The Cesàro average error probability `(1 / n) ∑_{i=1}^n ℙ_{H=hyp}^{π, 𝒜}[Ĥ(Rᵢ) ≠ hyp]`. -/
noncomputable def cesaroErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, stepErrorProb D A hyp i

theorem cesaroErrorProb_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    cesaroErrorProb D A hyp n = (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, stepErrorProb D A hyp i := by rfl

/-- Cesàro error probability equals the sum of Cesàro state probabilities on `{s | Ĥ(s) ≠ hyp}`. -/
theorem cesaroErrorProb_eq_sum_cesaroStateProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    cesaroErrorProb D A hyp n =
      ∑ s : Fin S, if D.decide s ≠ hyp then cesaroStateProb D A n s else 0 := by
  simp only [cesaroErrorProb_def, stepErrorProb_def, cesaroStateProb_def]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

/-- Cesàro average error probability is non-negative. -/
theorem cesaroErrorProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    0 ≤ cesaroErrorProb D A hyp n :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ stepErrorProb_nonneg D hP A hyp i)

/-- Cesàro average error probability is at most `1`. -/
theorem cesaroErrorProb_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P : Set (X → ℝ)}
    (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    cesaroErrorProb D A hyp n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [cesaroErrorProb_def]
  · rw [cesaroErrorProb_eq_sum_cesaroStateProb,
      ← sum_cesaroStateProb_eq_one D hP A (Nat.one_le_iff_ne_zero.mpr hn)]
    refine sum_le_sum fun s _ ↦ ?_
    split_ifs
    exacts [le_rfl, cesaroStateProb_nonneg D hP A n s]

/-- The sequence `n ↦ cesaroErrorProb D A hyp n` is bounded above as `n → ∞`. -/
theorem isBoundedUnder_le_cesaroErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ cesaroErrorProb D A hyp n) :=
  ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ cesaroErrorProb_le_one D hP A hyp n)⟩

/-- The sequence `n ↦ cesaroErrorProb D A hyp n` is cobounded above as `n → ∞`. -/
theorem isCoboundedUnder_le_cesaroErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ cesaroErrorProb D A hyp n) :=
  IsCoboundedUnder.of_frequently_ge
    (Filter.Eventually.of_forall fun n ↦ cesaroErrorProb_nonneg D hP A hyp n).frequently

/-- The asymptotic error probability under hypothesis `H = hyp` (`limsup` of Cesàro error, which
coincides with the Cesàro limit whenever it converges). -/
noncomputable def branchAsymptoticError {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ cesaroErrorProb D A hyp n) atTop

theorem branchAsymptoticError_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) :
    branchAsymptoticError D A hyp =
      Filter.limsup (fun n : ℕ ↦ cesaroErrorProb D A hyp n) atTop := by rfl

/-- Eventual upper bound on `cesaroErrorProb` bounds `branchAsymptoticError`. -/
theorem branchAsymptoticError_le_of_eventually_le {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) {b : ℝ}
    (hb : ∀ᶠ n in atTop, cesaroErrorProb D A hyp n ≤ b) : branchAsymptoticError D A hyp ≤ b :=
  limsup_le_of_le (isCoboundedUnder_le_cesaroErrorProb D hP A hyp) hb

/-- Eventual lower bound on `cesaroErrorProb` bounds `branchAsymptoticError` from below. -/
theorem le_branchAsymptoticError_of_eventually_le {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) {a : ℝ}
    (ha : ∀ᶠ n in atTop, a ≤ cesaroErrorProb D A hyp n) : a ≤ branchAsymptoticError D A hyp :=
  le_limsup_of_frequently_le ha.frequently (isBoundedUnder_le_cesaroErrorProb D hP A hyp)

/-- If `cesaroErrorProb D A hyp` converges to `L`, then `branchAsymptoticError D A hyp = L`. -/
theorem branchAsymptoticError_eq_of_tendsto {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ cesaroErrorProb D A hyp n) atTop (𝓝 L)) :
    branchAsymptoticError D A hyp = L := hL.limsup_eq

/-- Eventual upper bound by a sequence `u n → L` implies `branchAsymptoticError D A hyp ≤ L`. -/
theorem branchAsymptoticError_le_of_tendsto {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2)
    {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (hle : ∀ᶠ n in atTop, cesaroErrorProb D A hyp n ≤ u n) :
    branchAsymptoticError D A hyp ≤ L := by
  rw [← hu.limsup_eq]
  exact limsup_le_limsup hle (isCoboundedUnder_le_cesaroErrorProb D hP A hyp) hu.isBoundedUnder_le

/-- The branch asymptotic error probability is non-negative. -/
theorem branchAsymptoticError_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) :
    0 ≤ branchAsymptoticError D A hyp :=
  le_branchAsymptoticError_of_eventually_le D hP A hyp
    (Filter.Eventually.of_forall fun n ↦ cesaroErrorProb_nonneg D hP A hyp n)

/-- The branch asymptotic error probability is at most `1`. -/
theorem branchAsymptoticError_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (hyp : Fin 2) :
    branchAsymptoticError D A hyp ≤ 1 :=
  branchAsymptoticError_le_of_eventually_le D hP A hyp
    (Filter.Eventually.of_forall fun n ↦ cesaroErrorProb_le_one D hP A hyp n)

/-- The asymptotic error probability `P_e(π, Ĥ; 𝒜)` of a detector `D` against `(A₀, A₁)`. -/
noncomputable def asymptoticErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) : ℝ :=
  max (branchAsymptoticError D A0 0) (branchAsymptoticError D A1 1)

theorem asymptoticErrorProb_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) :
    asymptoticErrorProb D A0 A1 =
      max (branchAsymptoticError D A0 0) (branchAsymptoticError D A1 1) := by rfl

/-- The asymptotic error probability `P_e(π, Ĥ; 𝒜)` is non-negative. -/
theorem asymptoticErrorProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X) (A0 : AdvStrategy S X P0)
    (A1 : AdvStrategy S X P1) : 0 ≤ asymptoticErrorProb D A0 A1 :=
  le_trans (branchAsymptoticError_nonneg D hP0 A0 0) (le_max_left _ _)

/-- The asymptotic error probability `P_e(π, Ĥ; 𝒜)` is at most `1`. -/
theorem asymptoticErrorProb_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) :
    asymptoticErrorProb D A0 A1 ≤ 1 :=
  max_le (branchAsymptoticError_le_one D hP0 A0 0) (branchAsymptoticError_le_one D hP1 A1 1)

/-- The worst-case adversarial risk `sup_𝒜 P_e(π, Ĥ; 𝒜)` of a fixed `S`-state detector `D`. -/
noncomputable def detectorRisk {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    (P0 P1 : Set (X → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1),
    r = asymptoticErrorProb D A0 A1}

theorem detectorRisk_def {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    (P0 P1 : Set (X → ℝ)) :
    detectorRisk D P0 P1 =
      sSup {r : ℝ | ∃ (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1),
        r = asymptoticErrorProb D A0 A1} := by rfl

/-- The set of achievable asymptotic error probabilities for a detector `D` is bounded above. -/
theorem bddAbove_detectorRisk_set {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    BddAbove {r : ℝ | ∃ (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1),
      r = asymptoticErrorProb D A0 A1} :=
  ⟨1, fun _ ⟨A0, A1, hr⟩ ↦ hr ▸ asymptoticErrorProb_le_one D hP0 hP1 A0 A1⟩

/-- For any strategy pair `(A₀, A₁)`, `asymptoticErrorProb D A0 A1 ≤ detectorRisk D P0 P1`. -/
theorem le_detectorRisk {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) :
    asymptoticErrorProb D A0 A1 ≤ detectorRisk D P0 P1 :=
  le_csSup (bddAbove_detectorRisk_set D hP0 hP1) ⟨A0, A1, rfl⟩

/-- Uniform upper bound over all strategy pairs `(A₀, A₁)` bounds `detectorRisk D P0 P1`. -/
theorem detectorRisk_le {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty) {b : ℝ}
    (hb : ∀ (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1), asymptoticErrorProb D A0 A1 ≤ b) :
    detectorRisk D P0 P1 ≤ b := by
  rcases hP0_ne with ⟨p, hp⟩
  rcases hP1_ne with ⟨q, hq⟩
  refine csSup_le ⟨_, constAdvStrategy S p hp, constAdvStrategy S q hq, rfl⟩ ?_
  rintro _ ⟨A0, A1, rfl⟩
  exact hb A0 A1

/-- The detector risk is non-negative when `P₀, P₁` are non-empty subsets of `Δ(X)`. -/
theorem detectorRisk_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    0 ≤ detectorRisk D P0 P1 := by
  rcases hP0_ne with ⟨p, hp⟩
  rcases hP1_ne with ⟨q, hq⟩
  exact (asymptoticErrorProb_nonneg D hP0 (constAdvStrategy S p hp)
    (constAdvStrategy S q hq)).trans
    (le_detectorRisk D hP0 hP1 (constAdvStrategy S p hp) (constAdvStrategy S q hq))

/-- The detector risk is at most `1` when `P₀, P₁` are non-empty subsets of `Δ(X)`. -/
theorem detectorRisk_le_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P0 P1 : Set (X → ℝ)} (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) :
    detectorRisk D P0 P1 ≤ 1 :=
  detectorRisk_le D hP0_ne hP1_ne fun A0 A1 ↦ asymptoticErrorProb_le_one D hP0 hP1 A0 A1

/-- The asymptotic minimax risk `P_e^*(S) = inf_{π, Ĥ} sup_𝒜 P_e(π, Ĥ; 𝒜)`. -/
noncomputable def minimaxRisk {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (S : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ D : Detector S X, r = detectorRisk D P0 P1}

theorem minimaxRisk_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (S : ℕ) :
    minimaxRisk P0 P1 S = sInf {r : ℝ | ∃ D : Detector S X, r = detectorRisk D P0 P1} := by rfl

/-- When `S > 0`, the type of `S`-state detectors is non-empty. -/
theorem nonempty_detector_of_pos {S : ℕ} (X : Type*) (hS : 0 < S) : Nonempty (Detector S X) := by
  let s₀ : Fin S := ⟨0, hS⟩
  exact ⟨⟨fun _ _ t ↦ if t = s₀ then 1 else 0, fun _ _ _ ↦ by split_ifs <;> norm_num,
    fun _ _ ↦ by simp, fun _ ↦ 0, s₀⟩⟩

/-- The set of detector risks is bounded below by `0`. -/
theorem bddBelow_minimaxRisk_set {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (S : ℕ) :
    BddBelow {r : ℝ | ∃ D : Detector S X, r = detectorRisk D P0 P1} :=
  ⟨0, fun _ ⟨D, hD⟩ ↦ hD ▸ detectorRisk_nonneg D hP0_ne hP1_ne hP0 hP1⟩

/-- The minimax risk `P_e^*(S)` is at most `detectorRisk D P0 P1` for any detector `D`. -/
theorem minimaxRisk_le {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (D : Detector S X) :
    minimaxRisk P0 P1 S ≤ detectorRisk D P0 P1 :=
  csInf_le (bddBelow_minimaxRisk_set hP0_ne hP1_ne hP0 hP1 S) ⟨D, rfl⟩

/-- Uniform lower bound over all `S`-state detectors (with `0 < S`) bounds `minimaxRisk`. -/
theorem le_minimaxRisk {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)} (hS : 0 < S) {a : ℝ}
    (ha : ∀ D : Detector S X, a ≤ detectorRisk D P0 P1) : a ≤ minimaxRisk P0 P1 S := by
  rcases nonempty_detector_of_pos X hS with ⟨D₀⟩
  refine le_csInf ⟨_, D₀, rfl⟩ ?_
  rintro _ ⟨D, rfl⟩
  exact ha D

/-- For `0 < S` and non-empty `P₀, P₁ ⊆ Δ(X)`, `0 ≤ minimaxRisk P0 P1 S`. -/
theorem minimaxRisk_nonneg {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (hS : 0 < S) :
    0 ≤ minimaxRisk P0 P1 S :=
  le_minimaxRisk hS fun D ↦ detectorRisk_nonneg D hP0_ne hP1_ne hP0 hP1

/-- For `0 < S` and non-empty `P₀, P₁ ⊆ Δ(X)`, `minimaxRisk P0 P1 S ≤ 1`. -/
theorem minimaxRisk_le_one {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (hS : 0 < S) :
    minimaxRisk P0 P1 S ≤ 1 := by
  rcases nonempty_detector_of_pos X hS with ⟨D₀⟩
  exact (minimaxRisk_le hP0_ne hP1_ne hP0 hP1 D₀).trans
    (detectorRisk_le_one D₀ hP0_ne hP1_ne hP0 hP1)

/-- Extended-real asymptotic error exponent `Γ(P₀, P₁) = lim_{S → ∞} -(1 / S) log P_e^*(S)` in
`EReal`, using `ENNReal.log` so `P_e^*(S) = 0` faithfully yields `-log 0 = +∞` (`⊤ : EReal`). -/
noncomputable def errorExponent {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : EReal :=
  limUnder atTop
    (fun S : ℕ ↦ -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (minimaxRisk P0 P1 S)))

theorem errorExponent_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    errorExponent P0 P1 =
      limUnder atTop (fun S : ℕ ↦
        -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (minimaxRisk P0 P1 S))) := by rfl

/-- Real-valued asymptotic error exponent `lim_{S → ∞} -(1 / S) log P_e^*(S)` for finite-exponent
regimes where `P_e^*(S) > 0`. -/
noncomputable def realErrorExponent {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : ℝ :=
  limUnder atTop (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (minimaxRisk P0 P1 S))

theorem realErrorExponent_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    realErrorExponent P0 P1 =
      limUnder atTop (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (minimaxRisk P0 P1 S)) := by rfl

end Papers.arxiv_2605_12063

end
