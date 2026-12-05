module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive Partial-Detection Group Testing Model

Core model definitions for `arXiv:2608.11858` (*A Tight Scale-Locality Bound for Partial Detection
in Non-Adaptive Group Testing*, Section 2), including group test outcomes, randomized non-adaptive
algorithms, success probabilities, uniform fixed-cardinality defective distributions, dyadic scale
parameters, and canonical pushforward to finite deterministic-algorithm distributions.

## Main definitions

- `Papers.arxiv_2608_11858.testResult`: pooled OR test outcome `T_I(Q) = 1[Q ∩ I ≠ ∅]`.
- `Papers.arxiv_2608_11858.RandomizedNonAdaptiveAlgorithm`: randomized non-adaptive group testing
  algorithm using `q` tests over a seed distribution `PMF Seed`.
- `Papers.arxiv_2608_11858.RandomizedNonAdaptiveAlgorithm.answerVector`, `succeeds`,
  `successProb`, `SucceedsWithProb`, `SucceedsWithProbFrom`.
- `Papers.arxiv_2608_11858.uniformSubset`: uniform distribution over all `d`-subsets of `Fin n`.
- `Papers.arxiv_2608_11858.scaleDefectiveCount`, `Papers.arxiv_2608_11858.maxScaleIndex`:
  dyadic defective scales `d_j = 4 * ℓ * 2 ^ j` and largest scale index `m = ⌊log₂(n/ℓ)⌋ - 4`.
- `Papers.arxiv_2608_11858.DetAlg` and `RandomizedNonAdaptiveAlgorithm.toDetAlg`: canonical
  reduction of an arbitrary seed space to a finite deterministic-algorithm distribution.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

universe u

/-! ### Group test outcomes -/

/-- Pooled group test outcome `T_I(Q) = 1[Q ∩ I ≠ ∅]` on ground set `Fin n`. -/
def testResult {n : ℕ} (I Q : Finset (Fin n)) : Bool :=
  decide (¬ Disjoint Q I)

/-- `testResult I Q = true` iff `Q` intersects `I`. -/
@[simp]
theorem testResult_eq_true_iff {n : ℕ} (I Q : Finset (Fin n)) :
    testResult I Q = true ↔ ¬ Disjoint Q I := by
  simp [testResult]

/-- `testResult I Q = false` iff `Q` is disjoint from `I`. -/
@[simp]
theorem testResult_eq_false_iff {n : ℕ} (I Q : Finset (Fin n)) :
    testResult I Q = false ↔ Disjoint Q I := by
  simp [testResult]

/-- `testResult I Q = true` iff there exists an element lying in both `Q` and `I`. -/
theorem testResult_eq_true_iff_exists {n : ℕ} (I Q : Finset (Fin n)) :
    testResult I Q = true ↔ ∃ x ∈ Q, x ∈ I := by
  rw [testResult_eq_true_iff, Finset.not_disjoint_iff]

/-- `testResult I Q = false` iff no element of `Q` lies in `I`. -/
theorem testResult_eq_false_iff_forall {n : ℕ} (I Q : Finset (Fin n)) :
    testResult I Q = false ↔ ∀ x ∈ Q, x ∉ I := by
  rw [testResult_eq_false_iff, Finset.disjoint_left]

/-- An empty test always returns `false`. -/
@[simp]
theorem testResult_empty_right {n : ℕ} (I : Finset (Fin n)) :
    testResult I ∅ = false := by
  simp

/-- With no defectives, every test returns `false`. -/
@[simp]
theorem testResult_empty_left {n : ℕ} (Q : Finset (Fin n)) :
    testResult ∅ Q = false := by
  simp

/-! ### Randomized non-adaptive group testing algorithms -/

/-- A randomized non-adaptive group testing algorithm on ground set `Fin n` making `q` tests.
Given a random seed `s : Seed` drawn from `seedDist`, it fixes `q` deterministic tests
`tests s : Fin q → Finset (Fin n)` and maps the seed and answer vector to an output set
`output s y : Finset (Fin n)`. -/
@[ext]
structure RandomizedNonAdaptiveAlgorithm (n q : ℕ) (Seed : Type u) where
  /-- Distribution over the random seed `S`. -/
  seedDist : PMF Seed
  /-- Deterministic test family `Q_1(s), …, Q_q(s) ⊆ [n]` selected by seed `s`. -/
  tests : Seed → Fin q → Finset (Fin n)
  /-- Output decoder `L(s, y) ⊆ [n]` mapping seed and answer vector to a candidate set. -/
  output : Seed → (Fin q → Bool) → Finset (Fin n)

namespace RandomizedNonAdaptiveAlgorithm

/-- Answer vector `Y(I, s) = (T_I(Q_1(s)), …, T_I(Q_q(s))) ∈ {0, 1}^q`. -/
def answerVector {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (I : Finset (Fin n)) (s : Seed) :
    Fin q → Bool :=
  fun i ↦ testResult I (alg.tests s i)

/-- Coordinate evaluation of `answerVector`. -/
theorem answerVector_apply {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (I : Finset (Fin n)) (s : Seed)
    (i : Fin q) :
    alg.answerVector I s i = testResult I (alg.tests s i) := by
  rfl

/-- Success predicate on defective set `I`: the output set `L = L(s, Y(I, s))` satisfies
`|L| = ℓ` and `L ⊆ I`. -/
def succeeds {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n))
    (s : Seed) : Prop :=
  (alg.output s (alg.answerVector I s)).card = ℓ ∧ alg.output s (alg.answerVector I s) ⊆ I

/-- Unfolding characterization of `succeeds`. -/
theorem succeeds_iff {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n))
    (s : Seed) :
    alg.succeeds ℓ I s ↔
      (alg.output s (alg.answerVector I s)).card = ℓ ∧
        alg.output s (alg.answerVector I s) ⊆ I := by
  rfl

/-- Success probability of `alg` on defective set `I` over the random seed `S`. -/
def successProb {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n)) : ℝ :=
  (alg.seedDist.toOuterMeasure {s | alg.succeeds ℓ I s}).toReal

/-- Express `successProb` as the real outer measure of the success event. -/
theorem successProb_eq_toOuterMeasure {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n)) :
    alg.successProb ℓ I =
      (alg.seedDist.toOuterMeasure {s | alg.succeeds ℓ I s}).toReal := by
  rfl

/-- `successProb` lies in `[0, 1]`. -/
theorem successProb_nonneg {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n)) :
    0 ≤ alg.successProb ℓ I :=
  ENNReal.toReal_nonneg

/-- `successProb` is at most `1`. -/
theorem successProb_le_one {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n)) :
    alg.successProb ℓ I ≤ 1 := by
  unfold successProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using toOuterMeasure_le_one alg.seedDist {s | alg.succeeds ℓ I s})

/-- An algorithm succeeds with probability at least `p` on every defective set of size `≥ dMin`. -/
def SucceedsWithProbFrom {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ dMin : ℕ) (p : ℝ) : Prop :=
  ∀ I : Finset (Fin n), dMin ≤ I.card → p ≤ alg.successProb ℓ I

/-- Pointwise characterization of `SucceedsWithProbFrom`. -/
theorem succeedsWithProbFrom_iff {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ dMin : ℕ) (p : ℝ) :
    alg.SucceedsWithProbFrom ℓ dMin p ↔
      ∀ I : Finset (Fin n), dMin ≤ I.card → p ≤ alg.successProb ℓ I := by
  rfl

/-- An algorithm succeeds with probability at least `p` on every defective set `I` with `|I| ≥ ℓ`
(Section 2 of `arXiv:2608.11858`). -/
def SucceedsWithProb {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (p : ℝ) : Prop :=
  alg.SucceedsWithProbFrom ℓ ℓ p

/-- Pointwise characterization of `SucceedsWithProb`. -/
theorem succeedsWithProb_iff {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (p : ℝ) :
    alg.SucceedsWithProb ℓ p ↔
      ∀ I : Finset (Fin n), ℓ ≤ I.card → p ≤ alg.successProb ℓ I := by
  rfl

/-- Monotonicity of `SucceedsWithProbFrom` in the minimum defective-set size `dMin`. -/
theorem SucceedsWithProbFrom.mono_dMin {n q : ℕ} {Seed : Type u}
    {alg : RandomizedNonAdaptiveAlgorithm n q Seed} {ℓ d₁ d₂ : ℕ} {p : ℝ}
    (h : alg.SucceedsWithProbFrom ℓ d₁ p) (hd : d₁ ≤ d₂) :
    alg.SucceedsWithProbFrom ℓ d₂ p :=
  fun I hI ↦ h I (hd.trans hI)

/-- `SucceedsWithProb` implies `SucceedsWithProbFrom` for any `dMin ≥ ℓ`. -/
theorem SucceedsWithProb.toFrom {n q : ℕ} {Seed : Type u}
    {alg : RandomizedNonAdaptiveAlgorithm n q Seed} {ℓ dMin : ℕ} {p : ℝ}
    (h : alg.SucceedsWithProb ℓ p) (hd : ℓ ≤ dMin) :
    alg.SucceedsWithProbFrom ℓ dMin p :=
  SucceedsWithProbFrom.mono_dMin h hd

end RandomizedNonAdaptiveAlgorithm

/-! ### Canonical reduction to a finite deterministic-algorithm seed space -/

/-- A deterministic non-adaptive group testing algorithm on `Fin n` with `q` tests consists of a
fixed test family and a fixed decoder. -/
abbrev DetAlg (n q : ℕ) : Type :=
  (Fin q → Finset (Fin n)) × ((Fin q → Bool) → Finset (Fin n))

/-- Pushforward of an arbitrary randomized non-adaptive algorithm (with any seed space `Seed`) onto
the finite seed space `DetAlg n q`. -/
def RandomizedNonAdaptiveAlgorithm.toDetAlg {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) :
    RandomizedNonAdaptiveAlgorithm n q (DetAlg n q) where
  seedDist := alg.seedDist.map fun s ↦ (alg.tests s, alg.output s)
  tests d := d.1
  output d := d.2

/-- The canonical pushforward `alg.toDetAlg` preserves success probability on every defective set
`I`. -/
@[simp]
theorem RandomizedNonAdaptiveAlgorithm.successProb_toDetAlg {n q : ℕ} {Seed : Type u}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (ℓ : ℕ) (I : Finset (Fin n)) :
    alg.toDetAlg.successProb ℓ I = alg.successProb ℓ I := by
  unfold RandomizedNonAdaptiveAlgorithm.successProb RandomizedNonAdaptiveAlgorithm.toDetAlg
  congr 1
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- `alg.toDetAlg` preserves `SucceedsWithProbFrom`. -/
theorem RandomizedNonAdaptiveAlgorithm.SucceedsWithProbFrom.toDetAlg {n q : ℕ} {Seed : Type u}
    {alg : RandomizedNonAdaptiveAlgorithm n q Seed} {ℓ dMin : ℕ} {p : ℝ}
    (h : alg.SucceedsWithProbFrom ℓ dMin p) :
    alg.toDetAlg.SucceedsWithProbFrom ℓ dMin p := by
  intro I hI
  rw [alg.successProb_toDetAlg]
  exact h I hI

/-- `alg.toDetAlg` preserves `SucceedsWithProb`. -/
theorem RandomizedNonAdaptiveAlgorithm.SucceedsWithProb.toDetAlg {n q : ℕ} {Seed : Type u}
    {alg : RandomizedNonAdaptiveAlgorithm n q Seed} {ℓ : ℕ} {p : ℝ}
    (h : alg.SucceedsWithProb ℓ p) :
    alg.toDetAlg.SucceedsWithProb ℓ p :=
  RandomizedNonAdaptiveAlgorithm.SucceedsWithProbFrom.toDetAlg h

/-! ### Uniform distribution over `d`-subsets of `Fin n` -/

/-- The finset of all `d`-element subsets of `Fin n` is nonempty whenever `d ≤ n`. -/
theorem powersetCard_univ_nonempty {n d : ℕ} (hd : d ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard d).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos hd

/-- Uniform distribution over all `d`-element subsets of `Fin n`. -/
def uniformSubset (n d : ℕ) (hd : d ≤ n) : PMF (Finset (Fin n)) :=
  uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard d)
    (powersetCard_univ_nonempty hd)

/-- Support characterization for `uniformSubset`. -/
theorem mem_support_uniformSubset_iff {n d : ℕ} (hd : d ≤ n) (I : Finset (Fin n)) :
    I ∈ (uniformSubset n d hd).support ↔ I.card = d := by
  simp [uniformSubset]

/-- Probability mass of a subset under `uniformSubset`. -/
theorem uniformSubset_apply {n d : ℕ} (hd : d ≤ n) (I : Finset (Fin n)) :
    uniformSubset n d hd I =
      if I.card = d then ((n.choose d : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformSubset, uniformOfFinset_apply, Finset.card_powersetCard]

/-- Real event probability under `uniformSubset`. -/
theorem toOuterMeasure_uniformSubset_toReal {n d : ℕ} (hd : d ≤ n)
    (event : Set (Finset (Fin n))) [DecidablePred (· ∈ event)] :
    ((uniformSubset n d hd).toOuterMeasure event).toReal =
      (((Finset.univ : Finset (Fin n)).powersetCard d).filter (· ∈ event)).card /
        (n.choose d : ℝ) := by
  unfold uniformSubset
  rw [toOuterMeasure_uniformOfFinset_toReal]
  simp [Finset.card_powersetCard]

/-- Entropy of `uniformSubset n d hd` equals `log₂ (choose n d)`. -/
theorem entropy_uniformSubset {n d : ℕ} (hd : d ≤ n) :
    entropy (uniformSubset n d hd) = Real.logb 2 (n.choose d : ℝ) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).powersetCard d
  have hscard : s.card = n.choose d := by
    simp [s, Finset.card_powersetCard]
  have : Nonempty s := Finset.nonempty_coe_sort.mpr (powersetCard_univ_nonempty hd)
  have hmap : uniformSubset n d hd = (uniformOfFintype s).map Subtype.val := by
    exact (uniformOfFintype_finset_map_val s).symm
  rw [hmap, entropy_map_of_injective _ Subtype.val_injective, entropy_uniform]
  simp [hscard]

/-! ### Dyadic scale schedule (`Section 3.3`) -/

/-- Dyadic defective count `d_j = 4 * ℓ * 2 ^ j` at scale index `j`. -/
def scaleDefectiveCount (ℓ j : ℕ) : ℕ :=
  4 * ℓ * 2 ^ j

/-- Maximum scale index `m = ⌊log₂(n / (16 * ℓ))⌋ = ⌊log₂(n / ℓ)⌋ - 4`. -/
def maxScaleIndex (n ℓ : ℕ) : ℕ :=
  Nat.log 2 (n / (16 * ℓ))

/-- Unfolding equality for `maxScaleIndex`. -/
theorem maxScaleIndex_eq (n ℓ : ℕ) :
    maxScaleIndex n ℓ = Nat.log 2 (n / (16 * ℓ)) := by
  rfl

/-- Doubling recurrence `d_{j+1} = 2 * d_j`. -/
theorem scaleDefectiveCount_succ (ℓ j : ℕ) :
    scaleDefectiveCount ℓ (j + 1) = 2 * scaleDefectiveCount ℓ j := by
  unfold scaleDefectiveCount
  ring

/-- Additive shift law `d_{a + b} = d_a * 2 ^ b`. -/
theorem scaleDefectiveCount_add (ℓ a b : ℕ) :
    scaleDefectiveCount ℓ (a + b) = scaleDefectiveCount ℓ a * 2 ^ b := by
  unfold scaleDefectiveCount
  rw [pow_add]
  ring

/-- Base scale `d_0 = 4 * ℓ`. -/
@[simp]
theorem scaleDefectiveCount_zero (ℓ : ℕ) :
    scaleDefectiveCount ℓ 0 = 4 * ℓ := by
  unfold scaleDefectiveCount
  simp

/-- Every scale satisfies `ℓ ≤ d_j`. -/
theorem le_scaleDefectiveCount (ℓ j : ℕ) : ℓ ≤ scaleDefectiveCount ℓ j := by
  unfold scaleDefectiveCount
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  nlinarith

/-- Every scale satisfies `4 * ℓ ≤ d_j`. -/
theorem four_mul_le_scaleDefectiveCount (ℓ j : ℕ) : 4 * ℓ ≤ scaleDefectiveCount ℓ j := by
  unfold scaleDefectiveCount
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  nlinarith

/-- For `1 ≤ ℓ` and `16 * ℓ ≤ n`, `d_j ≤ n / 4` iff `j ≤ maxScaleIndex n ℓ`. -/
theorem scaleDefectiveCount_le_div_four_iff {n ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n) :
    4 * scaleDefectiveCount ℓ j ≤ n ↔ j ≤ maxScaleIndex n ℓ := by
  have h16pos : 0 < 16 * ℓ := by omega
  have hqpos : 0 < n / (16 * ℓ) := Nat.div_pos hn h16pos
  unfold scaleDefectiveCount maxScaleIndex
  rw [Nat.le_log_iff_pow_le (by norm_num) hqpos.ne', Nat.le_div_iff_mul_le h16pos]
  constructor <;> intro h <;> linarith

/-- Every scale `j ≤ maxScaleIndex n ℓ` satisfies `4 * d_j ≤ n`. -/
theorem four_mul_scaleDefectiveCount_le {n ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n)
    (hj : j ≤ maxScaleIndex n ℓ) :
    4 * scaleDefectiveCount ℓ j ≤ n :=
  (scaleDefectiveCount_le_div_four_iff hℓ hn).mpr hj

/-- Every scale `j ≤ maxScaleIndex n ℓ` satisfies `d_j ≤ n`. -/
theorem scaleDefectiveCount_le {n ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n)
    (hj : j ≤ maxScaleIndex n ℓ) :
    scaleDefectiveCount ℓ j ≤ n := by
  have h := four_mul_scaleDefectiveCount_le hℓ hn hj
  omega

/-- Every scale `j ≤ maxScaleIndex n ℓ` satisfies `1 ≤ d_j` when `1 ≤ ℓ`. -/
theorem scaleDefectiveCount_pos {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < scaleDefectiveCount ℓ j := by
  have h := le_scaleDefectiveCount ℓ j
  omega

end Papers.arxiv_2608_11858
