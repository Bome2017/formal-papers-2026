module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, "First server's effect on
   the expected number of games in tennis", arXiv:2605.04867, https://arxiv.org/abs/2605.04867.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2605_04867.SetModel

import Mathlib.Tactic.Positivity

/-!
# Best-of-Three Tennis Match Markov Chain and Serve-Order Transition Structure (`arXiv:2605.04867`)

This module formalizes the best-of-three sets tennis match sample space `MatchOutcome`, the Markov
chain match law `matchPMFOfProbs` and joint `(S₁, ω)` distribution `matchJointPMFOfProbs` with
`ProbabilityTheory.cond` bridges, the additive Markov expectation decomposition, the set-parity
transition identities, set-count invariance, the strict gap `M_A - M_B > 0`, and the best-of-three
match-win probability `p ^ 2 * (3 - 2 * p)` under standard Lean axioms.

## Main declarations

- `MatchOutcome`, `matchOutcomeEquiv`, `card_matchOutcome`, `sum_matchOutcome`: terminal outcome
  type (`2940` outcomes), disjoint-sum equivalence, discrete measurability, and Fubini summation.
- `MatchOutcome.numSets`, `MatchOutcome.secondServer`, `MatchOutcome.thirdServer`,
  `MatchOutcome.numSetsStartedByA`, `MatchOutcome.totalGames`, `MatchOutcome.margin`,
  `MatchOutcome.setsWonBy`, `MatchOutcome.winner`, `MatchOutcome.matchSum`: outcome accessors and
  additive match-sum bridges.
- `matchPMFOfProbs`, `priorServerPMF`, `matchJointPMFOfProbs`, `cond_matchJointPMFOfProbs_eq`,
  `real_cond_matchJointPMFOfProbs`, `integral_cond_matchJointPMFOfProbs`: Markov match law,
  prior server law, joint `(S₁, ω)` law, and `ProbabilityTheory.cond` bridges.
- `integral_matchPMFOfProbs_matchSum`, `integral_cond_matchJointPMFOfProbs_matchSum`: additive
  Markov match expectation decomposition in terms of `E[N | S₁ = σ]` and `E[N_A | S₁ = σ]`.
- `alphaOfProbs`, `betaOfProbs`, `gammaOfProbs`, `deltaOfProbs`, `transQOfProbs`,
  `transRhoOfProbs`, `transQOfProbs_A_sub_B`, `transRhoOfProbs_A_sub_B`: one-set winner-parity
  transition probabilities, measure bridges, and serve-transition asymmetries.
- `expectedNumSetsOfProbs`, `expectedNumSetsOfProbs_eq`, `expectedNumSetsOfProbs_A_eq_B`,
  `expectedNumSetsStartedByAOfProbs`, `expectedNumSetsStartedByAOfProbs_sub_eq`,
  `expectedNumSetsStartedByAOfProbs_sub_pos`: set-count invariance and `0 < M_A - M_B`.
- `matchWinProbOfProbs_eq`, `matchWinProbOfProbs_A_eq_B`: best-of-three match-win probability
  `p ^ 2 * (3 - 2 * p)` and initial-server invariance.

## Source correspondence

Source file: `main_2.tex`:
- Section 3 (`\label{claim:set_transition}`, lines 273-344): `alphaOfProbs`, `betaOfProbs`,
  `gammaOfProbs`, `deltaOfProbs`, `*_even_add_odd`, `transQOfProbs*`, `transRhoOfProbs*`.
- Section 3 (lines 351-385, 393-412): `integral_matchPMFOfProbs_matchSum`,
  `integral_cond_matchJointPMFOfProbs_matchSum`, `expectedNumSetsOfProbs*`,
  `expectedNumSetsStartedByAOfProbs*`.
- Section 1 (line 84) & Section 4 (lines 611-620): `matchWinProbOfProbs_eq`,
  `matchWinProbOfProbs_A_eq_B`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open ProbabilityTheory

namespace Papers.arxiv_2605_04867

section MatchOutcomeSpace

/-- Terminal outcome of a best-of-three sets tennis match, consisting of either two or three
terminal set scores. -/
inductive MatchOutcome
  | twoSets (first second : SetScore)
  | threeSets (first second third : SetScore)
  deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `Papers.arxiv_2605_04867.MatchOutcome` and the disjoint sum
`(SetScore × SetScore) ⊕ (SetScore × SetScore × SetScore)`. -/
def matchOutcomeEquiv :
    MatchOutcome ≃ (SetScore × SetScore) ⊕ (SetScore × SetScore × SetScore) where
  toFun | .twoSets sc₁ sc₂ => Sum.inl (sc₁, sc₂) | .threeSets sc₁ sc₂ sc₃ => Sum.inr (sc₁, sc₂, sc₃)
  invFun
    | Sum.inl (sc₁, sc₂) => .twoSets sc₁ sc₂
    | Sum.inr (sc₁, sc₂, sc₃) => .threeSets sc₁ sc₂ sc₃
  left_inv ω := by cases ω <;> rfl
  right_inv x := by rcases x with ⟨sc₁, sc₂⟩ | ⟨sc₁, sc₂, sc₃⟩ <;> rfl

/-- Unfolding formula for `Papers.arxiv_2605_04867.matchOutcomeEquiv`. -/
lemma matchOutcomeEquiv_def :
    matchOutcomeEquiv =
      { toFun := fun ω ↦ match ω with
          | .twoSets sc₁ sc₂ => Sum.inl (sc₁, sc₂)
          | .threeSets sc₁ sc₂ sc₃ => Sum.inr (sc₁, sc₂, sc₃)
        invFun := fun x ↦ match x with
          | Sum.inl (sc₁, sc₂) => .twoSets sc₁ sc₂
          | Sum.inr (sc₁, sc₂, sc₃) => .threeSets sc₁ sc₂ sc₃
        left_inv := fun ω ↦ by cases ω <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨sc₁, sc₂⟩ | ⟨sc₁, sc₂, sc₃⟩ <;> rfl } := rfl

@[simp, grind =] lemma matchOutcomeEquiv_twoSets (sc₁ sc₂ : SetScore) :
    matchOutcomeEquiv (.twoSets sc₁ sc₂) = Sum.inl (sc₁, sc₂) := rfl
@[simp, grind =] lemma matchOutcomeEquiv_threeSets (sc₁ sc₂ sc₃ : SetScore) :
    matchOutcomeEquiv (.threeSets sc₁ sc₂ sc₃) = Sum.inr (sc₁, sc₂, sc₃) := rfl
@[simp, grind =] lemma matchOutcomeEquiv_symm_inl (p : SetScore × SetScore) :
    matchOutcomeEquiv.symm (Sum.inl p) = .twoSets p.1 p.2 := rfl
@[simp, grind =] lemma matchOutcomeEquiv_symm_inr (p : SetScore × SetScore × SetScore) :
    matchOutcomeEquiv.symm (Sum.inr p) = .threeSets p.1 p.2.1 p.2.2 := rfl

/-- Canonical `Fintype` instance on `Papers.arxiv_2605_04867.MatchOutcome`. -/
instance instFintypeMatchOutcome : Fintype MatchOutcome :=
  Fintype.ofEquiv ((SetScore × SetScore) ⊕ (SetScore × SetScore × SetScore)) matchOutcomeEquiv.symm

/-- Canonical discrete `MeasurableSpace` instance on `Papers.arxiv_2605_04867.MatchOutcome`. -/
instance instMeasurableSpaceMatchOutcome : MeasurableSpace MatchOutcome := ⊤

/-- Discrete measurability of all subsets of `Papers.arxiv_2605_04867.MatchOutcome`. -/
instance instDiscreteMeasurableSpaceMatchOutcome :
    DiscreteMeasurableSpace MatchOutcome := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_matchOutcome : Fintype.card MatchOutcome = 2940 := by
  rw [Fintype.card_congr matchOutcomeEquiv]; simp [Fintype.card_sum, Fintype.card_prod]

/-- Fubini expansion of a sum over `Papers.arxiv_2605_04867.MatchOutcome` into sums over two-set
and three-set outcomes. -/
lemma sum_matchOutcome {M : Type*} [AddCommMonoid M] (g : MatchOutcome → M) :
    ∑ ω : MatchOutcome, g ω =
      (∑ sc₁ : SetScore, ∑ sc₂ : SetScore, g (.twoSets sc₁ sc₂)) +
        ∑ sc₁ : SetScore, ∑ sc₂ : SetScore, ∑ sc₃ : SetScore, g (.threeSets sc₁ sc₂ sc₃) := by
  rw [Fintype.sum_equiv matchOutcomeEquiv _ (fun x ↦ g (matchOutcomeEquiv.symm x))
    (fun ω ↦ by simp), Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_; rw [Fintype.sum_prod_type]; rfl

/-- Number of sets played in a match outcome (`2` or `3`). -/
def MatchOutcome.numSets : MatchOutcome → ℕ | .twoSets _ _ => 2 | .threeSets _ _ _ => 3
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.numSets`. -/
lemma MatchOutcome.numSets_def (ω : MatchOutcome) :
    ω.numSets = match ω with | .twoSets _ _ => 2 | .threeSets _ _ _ => 3 := rfl
@[simp, grind =] lemma MatchOutcome.numSets_twoSets (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).numSets = 2 := rfl
@[simp, grind =] lemma MatchOutcome.numSets_threeSets (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).numSets = 3 := rfl

/-- Initial server of the second set when `σ` served first in the match. -/
def MatchOutcome.secondServer (σ : Server) : MatchOutcome → Server
  | .twoSets sc₁ _ => sc₁.nextServer σ | .threeSets sc₁ _ _ => sc₁.nextServer σ
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.secondServer`. -/
lemma MatchOutcome.secondServer_def (σ : Server) (ω : MatchOutcome) :
    ω.secondServer σ = match ω with
      | .twoSets sc₁ _ => sc₁.nextServer σ | .threeSets sc₁ _ _ => sc₁.nextServer σ := rfl
@[simp, grind =] lemma MatchOutcome.secondServer_twoSets (σ : Server) (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).secondServer σ = sc₁.nextServer σ := rfl
@[simp, grind =] lemma MatchOutcome.secondServer_threeSets (σ : Server) (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).secondServer σ = sc₁.nextServer σ := rfl

/-- Initial server of the third set (determined by the first two set scores) when `σ` served
first in the match. -/
def MatchOutcome.thirdServer (σ : Server) : MatchOutcome → Server
  | .twoSets sc₁ sc₂ => sc₂.nextServer (sc₁.nextServer σ)
  | .threeSets sc₁ sc₂ _ => sc₂.nextServer (sc₁.nextServer σ)
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.thirdServer`. -/
lemma MatchOutcome.thirdServer_def (σ : Server) (ω : MatchOutcome) :
    ω.thirdServer σ = match ω with
      | .twoSets sc₁ sc₂ => sc₂.nextServer (sc₁.nextServer σ)
      | .threeSets sc₁ sc₂ _ => sc₂.nextServer (sc₁.nextServer σ) := rfl
@[simp, grind =] lemma MatchOutcome.thirdServer_twoSets (σ : Server) (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).thirdServer σ = sc₂.nextServer (sc₁.nextServer σ) := rfl
@[simp, grind =] lemma MatchOutcome.thirdServer_threeSets (σ : Server) (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).thirdServer σ = sc₂.nextServer (sc₁.nextServer σ) := rfl

/-- Number of played sets in the match whose initial server is `A`, given initial server `σ`. -/
def MatchOutcome.numSetsStartedByA (σ : Server) : MatchOutcome → ℕ
  | .twoSets sc₁ _ => (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0)
  | .threeSets sc₁ sc₂ _ =>
      (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0) +
        (if sc₂.nextServer (sc₁.nextServer σ) = .A then 1 else 0)
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.numSetsStartedByA`. -/
lemma MatchOutcome.numSetsStartedByA_def (σ : Server) (ω : MatchOutcome) :
    ω.numSetsStartedByA σ = match ω with
      | .twoSets sc₁ _ => (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0)
      | .threeSets sc₁ sc₂ _ =>
          (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0) +
            (if sc₂.nextServer (sc₁.nextServer σ) = .A then 1 else 0) := rfl
@[simp, grind =] lemma MatchOutcome.numSetsStartedByA_twoSets (σ : Server) (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).numSetsStartedByA σ =
      (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0) := rfl
@[simp, grind =] lemma MatchOutcome.numSetsStartedByA_threeSets (σ : Server)
    (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).numSetsStartedByA σ =
      (if σ = .A then 1 else 0) + (if sc₁.nextServer σ = .A then 1 else 0) +
        (if sc₂.nextServer (sc₁.nextServer σ) = .A then 1 else 0) := rfl

/-- Total number of games played in the match outcome (counting each tiebreak as one game). -/
def MatchOutcome.totalGames : MatchOutcome → ℕ
  | .twoSets sc₁ sc₂ => sc₁.totalGames + sc₂.totalGames
  | .threeSets sc₁ sc₂ sc₃ => sc₁.totalGames + sc₂.totalGames + sc₃.totalGames
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.totalGames`. -/
lemma MatchOutcome.totalGames_def (ω : MatchOutcome) :
    ω.totalGames = match ω with
      | .twoSets sc₁ sc₂ => sc₁.totalGames + sc₂.totalGames
      | .threeSets sc₁ sc₂ sc₃ => sc₁.totalGames + sc₂.totalGames + sc₃.totalGames := rfl
@[simp, grind =] lemma MatchOutcome.totalGames_twoSets (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).totalGames = sc₁.totalGames + sc₂.totalGames := rfl
@[simp, grind =] lemma MatchOutcome.totalGames_threeSets (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).totalGames =
      sc₁.totalGames + sc₂.totalGames + sc₃.totalGames := rfl

/-- Match game margin (`A`'s games minus `B`'s games) when `σ` served first. -/
def MatchOutcome.margin (σ : Server) : MatchOutcome → ℤ
  | .twoSets sc₁ sc₂ => sc₁.margin σ + sc₂.margin (sc₁.nextServer σ)
  | .threeSets sc₁ sc₂ sc₃ =>
      sc₁.margin σ + sc₂.margin (sc₁.nextServer σ) +
        sc₃.margin (sc₂.nextServer (sc₁.nextServer σ))
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.margin`. -/
lemma MatchOutcome.margin_def (σ : Server) (ω : MatchOutcome) :
    ω.margin σ = match ω with
      | .twoSets sc₁ sc₂ => sc₁.margin σ + sc₂.margin (sc₁.nextServer σ)
      | .threeSets sc₁ sc₂ sc₃ =>
          sc₁.margin σ + sc₂.margin (sc₁.nextServer σ) +
            sc₃.margin (sc₂.nextServer (sc₁.nextServer σ)) := rfl
@[simp, grind =] lemma MatchOutcome.margin_twoSets (σ : Server) (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).margin σ = sc₁.margin σ + sc₂.margin (sc₁.nextServer σ) := rfl
@[simp, grind =] lemma MatchOutcome.margin_threeSets (σ : Server) (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).margin σ =
      sc₁.margin σ + sc₂.margin (sc₁.nextServer σ) +
        sc₃.margin (sc₂.nextServer (sc₁.nextServer σ)) := rfl

/-- Number of sets won by `target` in the match outcome when `σ` served first. -/
def MatchOutcome.setsWonBy (σ target : Server) : MatchOutcome → ℕ
  | .twoSets sc₁ sc₂ =>
      (if sc₁.winner σ = target then 1 else 0) +
        (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0)
  | .threeSets sc₁ sc₂ sc₃ =>
      (if sc₁.winner σ = target then 1 else 0) +
        (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0) +
        (if sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = target then 1 else 0)
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.setsWonBy`. -/
lemma MatchOutcome.setsWonBy_def (σ target : Server) (ω : MatchOutcome) :
    ω.setsWonBy σ target = match ω with
      | .twoSets sc₁ sc₂ =>
          (if sc₁.winner σ = target then 1 else 0) +
            (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0)
      | .threeSets sc₁ sc₂ sc₃ =>
          (if sc₁.winner σ = target then 1 else 0) +
            (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0) +
            (if sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = target then 1 else 0) := rfl
@[simp, grind =] lemma MatchOutcome.setsWonBy_twoSets (σ target : Server) (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).setsWonBy σ target =
      (if sc₁.winner σ = target then 1 else 0) +
        (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0) := rfl
@[simp, grind =] lemma MatchOutcome.setsWonBy_threeSets (σ target : Server)
    (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).setsWonBy σ target =
      (if sc₁.winner σ = target then 1 else 0) +
        (if sc₂.winner (sc₁.nextServer σ) = target then 1 else 0) +
        (if sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = target then 1 else 0) := rfl

/-- Winner of the match when `σ` served first (`A` if `A` won strictly more sets than `B`,
otherwise `B`). -/
def MatchOutcome.winner (σ : Server) (ω : MatchOutcome) : Server :=
  if ω.setsWonBy σ .B < ω.setsWonBy σ .A then .A else .B
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.winner`. -/
lemma MatchOutcome.winner_def (σ : Server) (ω : MatchOutcome) :
    ω.winner σ = if ω.setsWonBy σ .B < ω.setsWonBy σ .A then .A else .B := rfl

/-- In a valid two-set match outcome (first two set winners equal), `A` wins the match if and only
if `A` wins both sets. -/
lemma MatchOutcome.winner_twoSets_eq_A_iff {σ : Server} {sc₁ sc₂ : SetScore}
    (h : sc₁.winner σ = sc₂.winner (sc₁.nextServer σ)) :
    (MatchOutcome.twoSets sc₁ sc₂).winner σ = .A ↔
      sc₁.winner σ = .A ∧ sc₂.winner (sc₁.nextServer σ) = .A := by
  rw [MatchOutcome.winner_def, MatchOutcome.setsWonBy_twoSets, MatchOutcome.setsWonBy_twoSets]
  cases hw₁ : sc₁.winner σ <;> cases hw₂ : sc₂.winner (sc₁.nextServer σ) <;> simp_all

/-- In a valid three-set match outcome (first two set winners distinct), `A` wins the match if and
only if `A` wins the third set. -/
lemma MatchOutcome.winner_threeSets_eq_A_iff {σ : Server} {sc₁ sc₂ sc₃ : SetScore}
    (h : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ)) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).winner σ = .A ↔
      sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = .A := by
  rw [MatchOutcome.winner_def, MatchOutcome.setsWonBy_threeSets, MatchOutcome.setsWonBy_threeSets]
  cases hw₁ : sc₁.winner σ <;> cases hw₂ : sc₂.winner (sc₁.nextServer σ) <;>
    cases hw₃ : sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) <;> simp_all

/-- Additive set-by-set functional `∑_{j ≤ N} f(S_j, sc_j)` along a match outcome with initial
server `σ`. -/
def MatchOutcome.matchSum (f : Server → SetScore → ℝ) (σ : Server) : MatchOutcome → ℝ
  | .twoSets sc₁ sc₂ => f σ sc₁ + f (sc₁.nextServer σ) sc₂
  | .threeSets sc₁ sc₂ sc₃ =>
      f σ sc₁ + f (sc₁.nextServer σ) sc₂ + f (sc₂.nextServer (sc₁.nextServer σ)) sc₃
/-- Unfolding formula for `Papers.arxiv_2605_04867.MatchOutcome.matchSum`. -/
lemma MatchOutcome.matchSum_def (f : Server → SetScore → ℝ) (σ : Server) (ω : MatchOutcome) :
    ω.matchSum f σ = match ω with
      | .twoSets sc₁ sc₂ => f σ sc₁ + f (sc₁.nextServer σ) sc₂
      | .threeSets sc₁ sc₂ sc₃ =>
          f σ sc₁ + f (sc₁.nextServer σ) sc₂ +
            f (sc₂.nextServer (sc₁.nextServer σ)) sc₃ := rfl
@[simp, grind =] lemma MatchOutcome.matchSum_twoSets (f : Server → SetScore → ℝ) (σ : Server)
    (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).matchSum f σ = f σ sc₁ + f (sc₁.nextServer σ) sc₂ := rfl
@[simp, grind =] lemma MatchOutcome.matchSum_threeSets (f : Server → SetScore → ℝ) (σ : Server)
    (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).matchSum f σ =
      f σ sc₁ + f (sc₁.nextServer σ) sc₂ + f (sc₂.nextServer (sc₁.nextServer σ)) sc₃ := rfl

/-- Real-cast total games as an additive match sum. -/
lemma MatchOutcome.matchSum_totalGames (σ : Server) (ω : MatchOutcome) :
    ω.matchSum (fun _ sc ↦ (sc.totalGames : ℝ)) σ = (ω.totalGames : ℝ) := by
  cases ω <;> simp [Nat.cast_add]

/-- Real-cast game margin as an additive match sum. -/
lemma MatchOutcome.matchSum_margin (σ : Server) (ω : MatchOutcome) :
    ω.matchSum (fun τ sc ↦ (sc.margin τ : ℝ)) σ = (ω.margin σ : ℝ) := by
  cases ω <;> simp [Int.cast_add]

/-- Real-cast number of sets as an additive match sum. -/
lemma MatchOutcome.matchSum_numSets (σ : Server) (ω : MatchOutcome) :
    ω.matchSum (fun _ _ ↦ (1 : ℝ)) σ = (ω.numSets : ℝ) := by cases ω <;> norm_num

/-- Real-cast number of sets started by `A` as an additive match sum. -/
lemma MatchOutcome.matchSum_numSetsStartedByA (σ : Server) (ω : MatchOutcome) :
    ω.matchSum (fun τ _ ↦ if τ = .A then (1 : ℝ) else 0) σ = (ω.numSetsStartedByA σ : ℝ) := by
  cases ω <;>
    (simp only [MatchOutcome.matchSum_twoSets, MatchOutcome.matchSum_threeSets,
      MatchOutcome.numSetsStartedByA_twoSets, MatchOutcome.numSetsStartedByA_threeSets,
      Nat.cast_add]; split_ifs <;> norm_num)

end MatchOutcomeSpace

section MatchMarkovLaw

section PriorServer

/-- For `π₀ ∈ [0, 1]`, the prior weights `(π₀, 1 - π₀)` on `Server` form a finite probability
distribution. -/
theorem isProbDist_priorServer {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1) :
    IsProbDist (fun σ : Server ↦ match σ with | .A => π₀ | .B => 1 - π₀) := by
  rw [isProbDist_iff]; refine ⟨fun σ ↦ ?_, by rw [sum_server]; ring⟩
  cases σ
  · exact hπ₀.1
  · exact sub_nonneg.mpr hπ₀.2

/-- Prior probability mass function on the opening server `S₁ ∈ {A, B}` assigning mass `π₀` to
`A` and `1 - π₀` to `B`. -/
noncomputable def priorServerPMF (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1) : PMF Server :=
  (isProbDist_priorServer hπ₀).toPMF
/-- Unfolding formula for `Papers.arxiv_2605_04867.priorServerPMF`. -/
lemma priorServerPMF_def (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1) :
    priorServerPMF π₀ hπ₀ = (isProbDist_priorServer hπ₀).toPMF := rfl
@[simp, grind =] lemma priorServerPMF_apply (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1) (σ : Server) :
    priorServerPMF π₀ hπ₀ σ = ENNReal.ofReal (match σ with | .A => π₀ | .B => 1 - π₀) := rfl

end PriorServer

section MatchMarkovProbs

variable (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1) (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1)

/-- Best-of-three Markov chain `PMF` over terminal match outcomes when `σ` serves first in set 1,
parameterized by hold probabilities `ga, gb ∈ [0, 1]` and tiebreak win probability `tA ∈ [0, 1]`. -/
noncomputable def matchPMFOfProbs (σ : Server) : PMF MatchOutcome :=
  (setScorePMFOfProbs ga gb tA hga hgb ht σ).bind fun sc₁ ↦
    let σ₂ := sc₁.nextServer σ
    (setScorePMFOfProbs ga gb tA hga hgb ht σ₂).bind fun sc₂ ↦
      if sc₁.winner σ = sc₂.winner σ₂ then PMF.pure (MatchOutcome.twoSets sc₁ sc₂)
      else
        let σ₃ := sc₂.nextServer σ₂
        (setScorePMFOfProbs ga gb tA hga hgb ht σ₃).bind fun sc₃ ↦
          PMF.pure (MatchOutcome.threeSets sc₁ sc₂ sc₃)

/-- Unfolding formula for `Papers.arxiv_2605_04867.matchPMFOfProbs`. -/
lemma matchPMFOfProbs_def (σ : Server) :
    matchPMFOfProbs ga gb tA hga hgb ht σ =
      (setScorePMFOfProbs ga gb tA hga hgb ht σ).bind fun sc₁ ↦
        let σ₂ := sc₁.nextServer σ
        (setScorePMFOfProbs ga gb tA hga hgb ht σ₂).bind fun sc₂ ↦
          if sc₁.winner σ = sc₂.winner σ₂ then PMF.pure (MatchOutcome.twoSets sc₁ sc₂)
          else
            let σ₃ := sc₂.nextServer σ₂
            (setScorePMFOfProbs ga gb tA hga hgb ht σ₃).bind fun sc₃ ↦
              PMF.pure (MatchOutcome.threeSets sc₁ sc₂ sc₃) := rfl

/-- Real-valued probability assigned by `matchPMFOfProbs` to a two-set outcome. -/
lemma matchPMFOfProbs_toReal_twoSets (σ : Server) (sc₁ sc₂ : SetScore) :
    (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal =
      if sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then
        setScoreDistOfProbs ga gb tA σ sc₁ *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0 := by
  have houter : matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂) =
      setScorePMFOfProbs ga gb tA hga hgb ht σ sc₁ *
        setScorePMFOfProbs ga gb tA hga hgb ht (sc₁.nextServer σ) sc₂ *
        (if sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then 1 else 0) := by
    rw [matchPMFOfProbs_def, PMF.bind_apply, tsum_eq_single sc₁]
    · simp only [PMF.bind_apply]; rw [tsum_eq_single sc₂]
      · split_ifs <;> simp [PMF.pure_apply]
      · intro a₂ ha₂; split_ifs <;> simp [PMF.pure_apply, ha₂.symm]
    · intro a₁ ha₁; simp only [PMF.bind_apply]
      rw [tsum_eq_zero_iff.mpr (fun a₂ ↦ by split_ifs <;> simp [PMF.pure_apply, ha₁.symm]),
        mul_zero]
  rw [houter, ENNReal.toReal_mul, ENNReal.toReal_mul, setScorePMFOfProbs_apply,
    setScorePMFOfProbs_apply,
    ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc₁),
    ENNReal.toReal_ofReal
      ((isProbDist_setScoreDistOfProbs hga hgb ht (sc₁.nextServer σ)).nonneg sc₂)]
  split_ifs <;> simp

/-- Real-valued probability assigned by `matchPMFOfProbs` to a three-set outcome. -/
lemma matchPMFOfProbs_toReal_threeSets (σ : Server) (sc₁ sc₂ sc₃ : SetScore) :
    (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal =
      if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
        setScoreDistOfProbs ga gb tA σ sc₁ *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
          setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃ else 0 := by
  have houter : matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃) =
      setScorePMFOfProbs ga gb tA hga hgb ht σ sc₁ *
        (setScorePMFOfProbs ga gb tA hga hgb ht (sc₁.nextServer σ) sc₂ *
          (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
            setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃ |> ENNReal.ofReal
          else 0)) := by
    rw [matchPMFOfProbs_def, PMF.bind_apply, tsum_eq_single sc₁]
    · simp only [PMF.bind_apply]; rw [tsum_eq_single sc₂]
      · by_cases hw : sc₁.winner σ = sc₂.winner (sc₁.nextServer σ)
        · simp [hw, PMF.pure_apply]
        · simp [hw, PMF.bind_apply, PMF.pure_apply, setScorePMFOfProbs_apply]
      · intro a₂ ha₂; split_ifs
        · simp [PMF.pure_apply]
        · rw [PMF.bind_apply, tsum_eq_zero_iff.mpr (fun a₃ ↦ by simp [PMF.pure_apply, ha₂.symm]),
            mul_zero]
    · intro a₁ ha₁; simp only [PMF.bind_apply]
      rw [tsum_eq_zero_iff.mpr fun a₂ ↦ ?_, mul_zero]
      split_ifs
      · simp [PMF.pure_apply]
      · rw [PMF.bind_apply, tsum_eq_zero_iff.mpr (fun a₃ ↦ by simp [PMF.pure_apply, ha₁.symm]),
          mul_zero]
  rw [houter, setScorePMFOfProbs_apply, setScorePMFOfProbs_apply]
  split_ifs with hne
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc₁),
      ENNReal.toReal_ofReal
        ((isProbDist_setScoreDistOfProbs hga hgb ht (sc₁.nextServer σ)).nonneg sc₂),
      ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht
        (sc₂.nextServer (sc₁.nextServer σ))).nonneg sc₃), mul_assoc]
  · simp

/-- Joint probability mass function on `(S₁, ω) : Server × MatchOutcome` formed from the prior
server distribution `priorServerPMF` and the conditional match law `matchPMFOfProbs`. -/
noncomputable def matchJointPMFOfProbs (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1) :
    PMF (Server × MatchOutcome) :=
  (priorServerPMF π₀ hπ₀).bind fun σ ↦
    (matchPMFOfProbs ga gb tA hga hgb ht σ).map fun ω ↦ (σ, ω)
/-- Unfolding formula for `Papers.arxiv_2605_04867.matchJointPMFOfProbs`. -/
lemma matchJointPMFOfProbs_def (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1) :
    matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀ =
      (priorServerPMF π₀ hπ₀).bind fun σ ↦
        (matchPMFOfProbs ga gb tA hga hgb ht σ).map fun ω ↦ (σ, ω) := rfl

@[simp, grind =] lemma matchJointPMFOfProbs_apply (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (σ : Server) (ω : MatchOutcome) :
    matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀ (σ, ω) =
      priorServerPMF π₀ hπ₀ σ * matchPMFOfProbs ga gb tA hga hgb ht σ ω := by
  rw [matchJointPMFOfProbs_def, PMF.bind_apply, tsum_eq_single σ]
  · simp only [PMF.map_apply, Prod.mk.injEq, true_and]; rw [tsum_eq_single ω]
    · simp
    · intro ω' hω'; simp [hω'.symm]
  · intro τ hτ
    have hzero : ((matchPMFOfProbs ga gb tA hga hgb ht τ).map fun ω' ↦ (τ, ω')) (σ, ω) = 0 := by
      simp only [PMF.map_apply, Prod.mk.injEq]
      exact tsum_eq_zero_iff.mpr fun ω' ↦ by simp [hτ.symm]
    rw [hzero, mul_zero]

private lemma priorServerPMF_ne_zero {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) : priorServerPMF π₀ hπ₀ σ ≠ 0 := by
  rw [priorServerPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  cases σ
  · exact hπ₀_ioo.1
  · exact sub_pos.mpr hπ₀_ioo.2

private lemma measure_matchJointPMFOfProbs_fst (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (σ : Server) :
    (matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure {x | x.1 = σ} =
      priorServerPMF π₀ hπ₀ σ := by
  rw [PMF.toMeasure_apply _ (Set.toFinite _).measurableSet, tsum_fintype, Fintype.sum_prod_type]
  have hsum : (∑ τ : Server, ∑ ω : MatchOutcome, {x : Server × MatchOutcome | x.1 = σ}.indicator
      (fun x ↦ matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀ x) (τ, ω)) =
      ∑ ω : MatchOutcome, priorServerPMF π₀ hπ₀ σ * matchPMFOfProbs ga gb tA hga hgb ht σ ω := by
    rw [Finset.sum_eq_single σ]
    · exact Finset.sum_congr rfl fun ω _ ↦ by simp [Set.indicator_of_mem]
    · intro τ _ hτ; exact Finset.sum_eq_zero fun ω _ ↦ by simp [Set.indicator_of_notMem, hτ]
    · intro hmem; exact (hmem (Finset.mem_univ σ)).elim
  have hone : ∑ ω : MatchOutcome, matchPMFOfProbs ga gb tA hga hgb ht σ ω = 1 :=
    (tsum_fintype _).symm.trans (matchPMFOfProbs ga gb tA hga hgb ht σ).tsum_coe
  rw [hsum, ← Finset.mul_sum, hone, mul_one]

/-- Conditioning the joint measure `(matchJointPMFOfProbs ...).toMeasure` on `{x | x.1 = σ}`
recovers the pushforward of `(matchPMFOfProbs ... σ).toMeasure` under `ω ↦ (σ, ω)`. -/
theorem cond_matchJointPMFOfProbs_eq {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ProbabilityTheory.cond (matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure
        {x | x.1 = σ} =
      ((matchPMFOfProbs ga gb tA hga hgb ht σ).map fun ω ↦ (σ, ω)).toMeasure := by
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  have hfst : MeasurableSet ({x : Server × MatchOutcome | x.1 = σ}) :=
    (Set.toFinite _).measurableSet
  have hmap : Measurable (fun ω : MatchOutcome ↦ (σ, ω)) := measurable_const.prodMk measurable_id
  rw [ProbabilityTheory.cond_apply hfst, measure_matchJointPMFOfProbs_fst]
  have hinter : (matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure ({x | x.1 = σ} ∩ s) =
      priorServerPMF π₀ hπ₀ σ *
        ((matchPMFOfProbs ga gb tA hga hgb ht σ).map fun ω ↦ (σ, ω)).toMeasure s := by
    rw [PMF.toMeasure_apply _ (hfst.inter hs), tsum_fintype, Fintype.sum_prod_type,
      PMF.toMeasure_map_apply _ _ _ hmap hs, PMF.toMeasure_apply _ (hmap hs), tsum_fintype,
      Finset.mul_sum, Finset.sum_eq_single σ]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hmem : (σ, ω) ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem]
    · intro τ _ hτ; exact Finset.sum_eq_zero fun ω _ ↦ by simp [Set.indicator_of_notMem, hτ]
    · intro hmem; exact (hmem (Finset.mem_univ σ)).elim
  rw [hinter, ← mul_assoc, ENNReal.inv_mul_cancel (priorServerPMF_ne_zero hπ₀ hπ₀_ioo σ)
    (by simp [priorServerPMF_apply]), one_mul]

/-- Real conditional probability of an event `{x | P x.2}` given `{x | x.1 = σ}` under the joint
distribution equals the probability of `{ω | P ω}` under `matchPMFOfProbs ... σ`. -/
theorem real_cond_matchJointPMFOfProbs {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) (P : MatchOutcome → Prop) :
    ((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[{x | P x.2} |
        {x | x.1 = σ}]).toReal =
      (matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {ω | P ω} := by
  have hcond := congrArg (fun μ : MeasureTheory.Measure (Server × MatchOutcome) ↦
    (μ {x | P x.2}).toReal) (cond_matchJointPMFOfProbs_eq ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ)
  have hmap : Measurable (fun ω : MatchOutcome ↦ (σ, ω)) := measurable_const.prodMk measurable_id
  rw [PMF.toMeasure_map_apply _ _ _ hmap (Set.toFinite _).measurableSet] at hcond
  exact hcond

/-- Real conditional probability of a server-dependent event `{x | Q x.1 x.2}` given
`{x | x.1 = σ}` under the joint distribution equals the probability of `{ω | Q σ ω}` under
`matchPMFOfProbs ... σ`. -/
theorem real_cond_matchJointPMFOfProbs_prod {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) (Q : Server → MatchOutcome → Prop) :
    ((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[{x | Q x.1 x.2} |
        {x | x.1 = σ}]).toReal =
      (matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {ω | Q σ ω} := by
  have hfst : MeasurableSet ({x : Server × MatchOutcome | x.1 = σ}) :=
    (Set.toFinite _).measurableSet
  have hinter : ({x : Server × MatchOutcome | x.1 = σ} ∩ {x | Q x.1 x.2}) =
      ({x : Server × MatchOutcome | x.1 = σ} ∩ {x | Q σ x.2}) := by
    ext ⟨τ, ω⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [← real_cond_matchJointPMFOfProbs ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ (fun ω ↦ Q σ ω),
    ← ProbabilityTheory.cond_inter_self hfst {x | Q x.1 x.2}, hinter,
    ProbabilityTheory.cond_inter_self hfst {x | Q σ x.2}]

/-- Conditional expectation of a joint observable `G x.1 x.2` given `{x | x.1 = σ}` equals the
expectation of `G σ` under `matchPMFOfProbs ... σ`. -/
theorem integral_cond_matchJointPMFOfProbs_prod {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) (G : Server → MatchOutcome → ℝ) :
    ∫ x, G x.1 x.2
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}]) =
      ∫ ω, G σ ω ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure := by
  have hmap : Measurable (fun ω : MatchOutcome ↦ (σ, ω)) := measurable_const.prodMk measurable_id
  have hG : Measurable (fun x : Server × MatchOutcome ↦ G x.1 x.2) :=
    fun t _ ↦ (Set.toFinite _).measurableSet
  rw [cond_matchJointPMFOfProbs_eq ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ,
    ← PMF.toMeasure_map _ _ hmap,
    MeasureTheory.integral_map hmap.aemeasurable hG.aestronglyMeasurable]

/-- Conditional expectation of a match observable `F x.2` given `{x | x.1 = σ}` equals its
expectation under `matchPMFOfProbs ... σ`. -/
theorem integral_cond_matchJointPMFOfProbs {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) (F : MatchOutcome → ℝ) :
    ∫ x, F x.2
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}]) =
      ∫ ω, F ω ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
  integral_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ (fun _ ω ↦ F ω)

end MatchMarkovProbs

end MatchMarkovLaw

section AdditiveMarkovExpectation

private lemma sum_setScoreDistOfProbs_uncond (ga gb tA : ℝ) (σ : Server) :
    ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc = 1 := by
  rw [sum_setScore]; cases σ <;> simp only [setScoreDistOfProbs_def, setReachSixSix_def] <;> ring

section AdditiveMarkovProbs

variable (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1) (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1)

private lemma integral_matchPMFOfProbs_matchSum_eq_eval (σ : Server)
    (f : Server → SetScore → ℝ) (F : Server → ℝ)
    (hF : ∀ τ : Server, F τ = ∑ sc : SetScore, f τ sc * setScoreDistOfProbs ga gb tA τ sc) :
    ∫ ω, ω.matchSum f σ ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure =
      F σ + (∑ sc₁ : SetScore, setScoreDistOfProbs ga gb tA σ sc₁ * F (sc₁.nextServer σ)) +
        ∑ sc₁ : SetScore, ∑ sc₂ : SetScore,
          if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
            setScoreDistOfProbs ga gb tA σ sc₁ *
              setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
              F (sc₂.nextServer (sc₁.nextServer σ)) else 0 := by
  rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]; rw [sum_matchOutcome]
  have h2 : ∀ sc₁ sc₂ : SetScore,
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal *
          (MatchOutcome.twoSets sc₁ sc₂).matchSum f σ =
        if sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            (f σ sc₁ + f (sc₁.nextServer σ) sc₂) else 0 := fun sc₁ sc₂ ↦ by
    rw [matchPMFOfProbs_toReal_twoSets, MatchOutcome.matchSum_twoSets]
    by_cases hw : sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) <;> simp [hw, mul_assoc]
  have h3 : ∀ sc₁ sc₂ : SetScore,
      (∑ sc₃ : SetScore,
          (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal *
            (MatchOutcome.threeSets sc₁ sc₂ sc₃).matchSum f σ) =
        (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            (f σ sc₁ + f (sc₁.nextServer σ) sc₂) else 0) +
        if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            F (sc₂.nextServer (sc₁.nextServer σ)) else 0 := fun sc₁ sc₂ ↦ by
    by_cases hne : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ)
    · have hc : ∀ sc₃ : SetScore,
          (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal *
              (MatchOutcome.threeSets sc₁ sc₂ sc₃).matchSum f σ =
            setScoreDistOfProbs ga gb tA σ sc₁ *
                setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
                (f σ sc₁ + f (sc₁.nextServer σ) sc₂) *
                setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃ +
              setScoreDistOfProbs ga gb tA σ sc₁ *
                setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
                (f (sc₂.nextServer (sc₁.nextServer σ)) sc₃ *
                  setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃) :=
        fun sc₃ ↦ by
          rw [matchPMFOfProbs_toReal_threeSets, MatchOutcome.matchSum_threeSets, ite_eq_left hne]
          ring
      simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_setScoreDistOfProbs_uncond,
        mul_one, ← hF, ite_eq_left hne]
    · simp [matchPMFOfProbs_toReal_threeSets, hne]
  simp only [h2, h3, Finset.sum_add_distrib]
  rw [← add_assoc]; congr 1
  have h12 : ∀ sc₁ sc₂ : SetScore,
      (if sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            (f σ sc₁ + f (sc₁.nextServer σ) sc₂) else 0) +
        (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            (f σ sc₁ + f (sc₁.nextServer σ) sc₂) else 0) =
        setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
          f σ sc₁ + setScoreDistOfProbs ga gb tA σ sc₁ *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ * f (sc₁.nextServer σ) sc₂ :=
    fun sc₁ sc₂ ↦ by
      by_cases hw : sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) <;> simp [hw] <;> ring
  simp only [← Finset.sum_add_distrib, h12]; simp only [Finset.sum_add_distrib]; congr 1
  · rw [hF σ]; refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    have hm : ∀ sc₂ : SetScore, setScoreDistOfProbs ga gb tA σ sc₁ *
        setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ * f σ sc₁ =
        f σ sc₁ * setScoreDistOfProbs ga gb tA σ sc₁ *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ := fun _ ↦ by ring
    simp only [hm, ← Finset.mul_sum, sum_setScoreDistOfProbs_uncond, mul_one]
  · refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    rw [hF (sc₁.nextServer σ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun sc₂ _ ↦ by ring

/-- Additive Markov match expectation decomposition: for any set-level functional `f`, the expected
match sum `E[∑_{j ≤ N} f(S_j, sc_j) | S₁ = σ]` decomposes linearly in `E[N | S₁ = σ]` and
`E[N_A | S₁ = σ]`. -/
theorem integral_matchPMFOfProbs_matchSum (σ : Server) (f : Server → SetScore → ℝ) :
    let F := fun τ ↦ ∑ sc : SetScore, f τ sc * setScoreDistOfProbs ga gb tA τ sc
    ∫ ω, ω.matchSum f σ ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure =
      F .B * (∫ ω, (ω.numSets : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) +
        (F .A - F .B) *
          (∫ ω, (ω.numSetsStartedByA σ : ℝ)
            ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) := by
  intro F
  have hmain := integral_matchPMFOfProbs_matchSum_eq_eval ga gb tA hga hgb ht σ f F (fun _ ↦ rfl)
  have hnum := integral_matchPMFOfProbs_matchSum_eq_eval ga gb tA hga hgb ht σ
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun τ ↦ by simp [sum_setScoreDistOfProbs_uncond])
  have hnumA := integral_matchPMFOfProbs_matchSum_eq_eval ga gb tA hga hgb ht σ
    (fun τ _ ↦ if τ = .A then (1 : ℝ) else 0) (fun τ ↦ if τ = .A then 1 else 0) (fun τ ↦ by
      rw [← Finset.mul_sum, sum_setScoreDistOfProbs_uncond, mul_one])
  have hF_lin : ∀ τ : Server, F τ = F .B * 1 + (F .A - F .B) * (if τ = .A then 1 else 0) :=
    fun τ ↦ by cases τ <;> simp
  have hmatch_num : (∫ ω, (ω.numSets : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
      ∫ ω, ω.matchSum (fun _ _ ↦ (1 : ℝ)) σ ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_numSets σ ω).symm)
  have hmatch_numA : (∫ ω, (ω.numSetsStartedByA σ : ℝ)
        ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
      ∫ ω, ω.matchSum (fun τ _ ↦ if τ = .A then (1 : ℝ) else 0) σ
        ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_numSetsStartedByA σ ω).symm)
  rw [hmatch_num, hmatch_numA, hmain, hnum, hnumA, hF_lin σ]
  have h2 : ∀ sc₁ : SetScore, setScoreDistOfProbs ga gb tA σ sc₁ * F (sc₁.nextServer σ) =
      F .B * (setScoreDistOfProbs ga gb tA σ sc₁ * 1) + (F .A - F .B) *
        (setScoreDistOfProbs ga gb tA σ sc₁ * (if sc₁.nextServer σ = .A then 1 else 0)) :=
    fun sc₁ ↦ by rw [hF_lin (sc₁.nextServer σ)]; ring
  have h3 : ∀ sc₁ sc₂ : SetScore, (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
      setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
        F (sc₂.nextServer (sc₁.nextServer σ)) else 0) = F .B * (if sc₁.winner σ ≠
        sc₂.winner (sc₁.nextServer σ) then setScoreDistOfProbs ga gb tA σ sc₁ *
        setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ * 1 else 0) + (F .A - F .B) *
        (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then setScoreDistOfProbs ga gb tA σ sc₁ *
        setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
        (if sc₂.nextServer (sc₁.nextServer σ) = .A then 1 else 0) else 0) := fun sc₁ sc₂ ↦ by
    by_cases hw : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ)
    · simp only [ite_eq_left hw, hF_lin (sc₂.nextServer (sc₁.nextServer σ))]; ring
    · simp [hw]
  simp only [h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Conditional expectation decomposition under `ProbabilityTheory.cond` on `{x | x.1 = σ}` for
any `0 < π₀ < 1`. -/
theorem integral_cond_matchJointPMFOfProbs_matchSum {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc 0 1)
    (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) (f : Server → SetScore → ℝ) :
    let F := fun τ ↦ ∑ sc : SetScore, f τ sc * setScoreDistOfProbs ga gb tA τ sc
    ∫ x, x.2.matchSum f x.1
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}]) =
      F .B * (∫ x, (x.2.numSets : ℝ)
          ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}])) +
        (F .A - F .B) * (∫ x, (x.2.numSetsStartedByA x.1 : ℝ)
          ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}])) := by
  rw [integral_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
      (fun τ ω ↦ ω.matchSum f τ),
    integral_cond_matchJointPMFOfProbs ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
      (fun ω ↦ (ω.numSets : ℝ)),
    integral_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
      (fun τ ω ↦ (ω.numSetsStartedByA τ : ℝ))]
  exact integral_matchPMFOfProbs_matchSum ga gb tA hga hgb ht σ f

end AdditiveMarkovProbs

end AdditiveMarkovExpectation

section TransitionStructure

private lemma real_pmf_toMeasure_setOf {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : PMF X) (P : X → Prop) [DecidablePred P] :
    μ.toMeasure.real {x | P x} = ∑ x : X, if P x then (μ x).toReal else 0 := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype]
  have hsum :
      (∑ x : X, {y | P y}.indicator (fun z ↦ μ z) x) = ∑ x : X, if P x then μ x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : P x <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hsum, ENNReal.toReal_sum (fun x _ ↦ by
    split_ifs
    · exact μ.apply_ne_top x
    · exact ENNReal.zero_ne_top)]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

private lemma setScore_nextServer_A_eq_A_iff (sc : SetScore) :
    sc.nextServer .A = .A ↔ sc.parity = .even := by
  rw [SetScore.nextServer_def, SetScore.parity_def, Parity.fromNat_def]
  by_cases h : Even sc.totalGames <;> simp [h]

private lemma setScore_nextServer_B_eq_A_iff (sc : SetScore) :
    sc.nextServer .B = .A ↔ sc.parity = .odd := by
  rw [SetScore.nextServer_def, SetScore.parity_def, Parity.fromNat_def]
  by_cases h : Even sc.totalGames <;> simp [h]

section TransitionProbs

variable (ga gb tA : ℝ)

/-- Probability `α_ℓ = P(W = A, L = ℓ | S = A)` that `A` wins a set with parity `ℓ` when `A`
serves first. -/
def alphaOfProbs (ℓ : Parity) : ℝ :=
  ∑ sc : SetScore,
    if sc.winner .A = .A ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .A sc else 0
/-- Unfolding formula for `Papers.arxiv_2605_04867.alphaOfProbs`. -/
lemma alphaOfProbs_def (ℓ : Parity) :
    alphaOfProbs ga gb tA ℓ = ∑ sc : SetScore,
      if sc.winner .A = .A ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .A sc else 0 := rfl

/-- Probability `β_ℓ = P(W = B, L = ℓ | S = A)` that `B` wins a set with parity `ℓ` when `A`
serves first. -/
def betaOfProbs (ℓ : Parity) : ℝ :=
  ∑ sc : SetScore,
    if sc.winner .A = .B ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .A sc else 0
/-- Unfolding formula for `Papers.arxiv_2605_04867.betaOfProbs`. -/
lemma betaOfProbs_def (ℓ : Parity) :
    betaOfProbs ga gb tA ℓ = ∑ sc : SetScore,
      if sc.winner .A = .B ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .A sc else 0 := rfl

/-- Probability `γ_ℓ = P(W = A, L = ℓ | S = B)` that `A` wins a set with parity `ℓ` when `B`
serves first. -/
def gammaOfProbs (ℓ : Parity) : ℝ :=
  ∑ sc : SetScore,
    if sc.winner .B = .A ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .B sc else 0
/-- Unfolding formula for `Papers.arxiv_2605_04867.gammaOfProbs`. -/
lemma gammaOfProbs_def (ℓ : Parity) :
    gammaOfProbs ga gb tA ℓ = ∑ sc : SetScore,
      if sc.winner .B = .A ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .B sc else 0 := rfl

/-- Probability `δ_ℓ = P(W = B, L = ℓ | S = B)` that `B` wins a set with parity `ℓ` when `B`
serves first. -/
def deltaOfProbs (ℓ : Parity) : ℝ :=
  ∑ sc : SetScore,
    if sc.winner .B = .B ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .B sc else 0
/-- Unfolding formula for `Papers.arxiv_2605_04867.deltaOfProbs`. -/
lemma deltaOfProbs_def (ℓ : Parity) :
    deltaOfProbs ga gb tA ℓ = ∑ sc : SetScore,
      if sc.winner .B = .B ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA .B sc else 0 := rfl

private lemma setScore_sum_winner_parity_eq (σ target : Server) :
    (∑ sc : SetScore,
        if sc.winner σ = target ∧ sc.parity = .even then setScoreDistOfProbs ga gb tA σ sc else 0) +
      (∑ sc : SetScore,
        if sc.winner σ = target ∧ sc.parity = .odd then setScoreDistOfProbs ga gb tA σ sc else 0) =
      ∑ sc : SetScore, if sc.winner σ = target then setScoreDistOfProbs ga gb tA σ sc else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun sc _ ↦ by cases sc.parity <;> simp

private lemma setScore_sum_winner_B_eq_one_sub (σ : Server) :
    (∑ sc : SetScore, if sc.winner σ = .B then setScoreDistOfProbs ga gb tA σ sc else 0) =
      1 - setWinProbOfProbs ga gb tA .A := by
  have hA : (∑ sc : SetScore, if sc.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc else 0) =
      setWinProbOfProbs ga gb tA .A := by
    cases σ
    · rw [← setWinProbOfProbs_def]
    · rw [← setWinProbOfProbs_def, setWinProbOfProbs_A_eq_B]
  rw [eq_sub_iff_add_eq, ← hA, ← Finset.sum_add_distrib]
  have hsplit :
      (∑ sc : SetScore,
          ((if sc.winner σ = .B then setScoreDistOfProbs ga gb tA σ sc else 0) +
            (if sc.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc else 0))) =
        ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc :=
    Finset.sum_congr rfl fun sc _ ↦ by cases sc.winner σ <;> simp
  rw [hsplit, sum_setScoreDistOfProbs_uncond]

/-- `α_e + α_o = p`, where `p` is the probability that `A` wins a set. -/
lemma alphaOfProbs_even_add_odd :
    alphaOfProbs ga gb tA .even + alphaOfProbs ga gb tA .odd = setWinProbOfProbs ga gb tA .A := by
  rw [alphaOfProbs_def, alphaOfProbs_def, setWinProbOfProbs_def]
  exact setScore_sum_winner_parity_eq ga gb tA .A .A

/-- `γ_e + γ_o = p`, where `p` is the probability that `A` wins a set. -/
lemma gammaOfProbs_even_add_odd :
    gammaOfProbs ga gb tA .even + gammaOfProbs ga gb tA .odd = setWinProbOfProbs ga gb tA .A := by
  rw [gammaOfProbs_def, gammaOfProbs_def, setWinProbOfProbs_A_eq_B, setWinProbOfProbs_def]
  exact setScore_sum_winner_parity_eq ga gb tA .B .A

/-- `β_e + β_o = 1 - p`, where `p` is the probability that `A` wins a set. -/
lemma betaOfProbs_even_add_odd :
    betaOfProbs ga gb tA .even + betaOfProbs ga gb tA .odd = 1 - setWinProbOfProbs ga gb tA .A := by
  rw [betaOfProbs_def, betaOfProbs_def, setScore_sum_winner_parity_eq]
  exact setScore_sum_winner_B_eq_one_sub ga gb tA .A

/-- `δ_e + δ_o = 1 - p`, where `p` is the probability that `A` wins a set. -/
lemma deltaOfProbs_even_add_odd :
    deltaOfProbs ga gb tA .even + deltaOfProbs ga gb tA .odd =
      1 - setWinProbOfProbs ga gb tA .A := by
  rw [deltaOfProbs_def, deltaOfProbs_def, setScore_sum_winner_parity_eq]
  exact setScore_sum_winner_B_eq_one_sub ga gb tA .B

/-- Probability `q_σ = P(S₂ = A | S₁ = σ)` that `A` serves first in set 2 given initial server
`σ`. -/
def transQOfProbs : Server → ℝ
  | .A => alphaOfProbs ga gb tA .even + betaOfProbs ga gb tA .even
  | .B => gammaOfProbs ga gb tA .odd + deltaOfProbs ga gb tA .odd
/-- Unfolding formula for `Papers.arxiv_2605_04867.transQOfProbs`. -/
lemma transQOfProbs_def (σ : Server) :
    transQOfProbs ga gb tA σ = match σ with
      | .A => alphaOfProbs ga gb tA .even + betaOfProbs ga gb tA .even
      | .B => gammaOfProbs ga gb tA .odd + deltaOfProbs ga gb tA .odd := rfl
@[simp, grind =] lemma transQOfProbs_A :
    transQOfProbs ga gb tA .A = alphaOfProbs ga gb tA .even + betaOfProbs ga gb tA .even := rfl
@[simp, grind =] lemma transQOfProbs_B :
    transQOfProbs ga gb tA .B = gammaOfProbs ga gb tA .odd + deltaOfProbs ga gb tA .odd := rfl

/-- Probability `ρ_σ = P(S₃ = A, N = 3 | S₁ = σ)` that a third set is played and started by `A`
given initial server `σ`. -/
def transRhoOfProbs : Server → ℝ
  | .A =>
      2 * alphaOfProbs ga gb tA .even * betaOfProbs ga gb tA .even +
        alphaOfProbs ga gb tA .odd * deltaOfProbs ga gb tA .odd +
        betaOfProbs ga gb tA .odd * gammaOfProbs ga gb tA .odd
  | .B =>
      gammaOfProbs ga gb tA .even * deltaOfProbs ga gb tA .odd +
        gammaOfProbs ga gb tA .odd * betaOfProbs ga gb tA .even +
        deltaOfProbs ga gb tA .even * gammaOfProbs ga gb tA .odd +
        deltaOfProbs ga gb tA .odd * alphaOfProbs ga gb tA .even
/-- Unfolding formula for `Papers.arxiv_2605_04867.transRhoOfProbs`. -/
lemma transRhoOfProbs_def (σ : Server) :
    transRhoOfProbs ga gb tA σ = match σ with
      | .A =>
          2 * alphaOfProbs ga gb tA .even * betaOfProbs ga gb tA .even +
            alphaOfProbs ga gb tA .odd * deltaOfProbs ga gb tA .odd +
            betaOfProbs ga gb tA .odd * gammaOfProbs ga gb tA .odd
      | .B =>
          gammaOfProbs ga gb tA .even * deltaOfProbs ga gb tA .odd +
            gammaOfProbs ga gb tA .odd * betaOfProbs ga gb tA .even +
            deltaOfProbs ga gb tA .even * gammaOfProbs ga gb tA .odd +
            deltaOfProbs ga gb tA .odd * alphaOfProbs ga gb tA .even := rfl
@[simp, grind =] lemma transRhoOfProbs_A :
    transRhoOfProbs ga gb tA .A =
      2 * alphaOfProbs ga gb tA .even * betaOfProbs ga gb tA .even +
        alphaOfProbs ga gb tA .odd * deltaOfProbs ga gb tA .odd +
        betaOfProbs ga gb tA .odd * gammaOfProbs ga gb tA .odd := rfl
@[simp, grind =] lemma transRhoOfProbs_B :
    transRhoOfProbs ga gb tA .B =
      gammaOfProbs ga gb tA .even * deltaOfProbs ga gb tA .odd +
        gammaOfProbs ga gb tA .odd * betaOfProbs ga gb tA .even +
        deltaOfProbs ga gb tA .even * gammaOfProbs ga gb tA .odd +
        deltaOfProbs ga gb tA .odd * alphaOfProbs ga gb tA .even := rfl

private lemma sum_setScore_nextServer_eq_A (σ : Server) :
    (∑ sc₁ : SetScore,
        if sc₁.nextServer σ = .A then setScoreDistOfProbs ga gb tA σ sc₁ else 0) =
      transQOfProbs ga gb tA σ := by
  cases σ
  · rw [transQOfProbs_A, alphaOfProbs_def, betaOfProbs_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    simp only [setScore_nextServer_A_eq_A_iff]; cases sc₁.winner .A <;> cases sc₁.parity <;> simp
  · rw [transQOfProbs_B, gammaOfProbs_def, deltaOfProbs_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    simp only [setScore_nextServer_B_eq_A_iff]; cases sc₁.winner .B <;> cases sc₁.parity <;> simp

private lemma sum_setScore_split_three_A (σ : Server) (g : Server → Parity → ℝ) :
    (∑ sc₁ : SetScore,
        (if sc₁.nextServer σ = .A then setScoreDistOfProbs ga gb tA σ sc₁ * g (sc₁.winner σ) .even
        else 0)) +
      (∑ sc₁ : SetScore,
        (if sc₁.nextServer σ = .B then setScoreDistOfProbs ga gb tA σ sc₁ * g (sc₁.winner σ) .odd
        else 0)) =
      match σ with
      | .A =>
          alphaOfProbs ga gb tA .even * g .A .even + betaOfProbs ga gb tA .even * g .B .even +
            alphaOfProbs ga gb tA .odd * g .A .odd + betaOfProbs ga gb tA .odd * g .B .odd
      | .B =>
          gammaOfProbs ga gb tA .odd * g .A .even + deltaOfProbs ga gb tA .odd * g .B .even +
            gammaOfProbs ga gb tA .even * g .A .odd + deltaOfProbs ga gb tA .even * g .B .odd := by
  cases σ
  · rw [alphaOfProbs_def, betaOfProbs_def, alphaOfProbs_def, betaOfProbs_def]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    have hB : sc₁.nextServer .A = .B ↔ sc₁.parity = .odd := by
      rw [SetScore.nextServer_def, SetScore.parity_def, Parity.fromNat_def]
      by_cases h : Even sc₁.totalGames <;> simp [h]
    simp only [setScore_nextServer_A_eq_A_iff, hB]
    cases sc₁.winner .A <;> cases sc₁.parity <;> simp
  · rw [gammaOfProbs_def, deltaOfProbs_def, gammaOfProbs_def, deltaOfProbs_def]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
    have hB : sc₁.nextServer .B = .B ↔ sc₁.parity = .even := by
      rw [SetScore.nextServer_def, SetScore.parity_def, Parity.fromNat_def]
      by_cases h : Even sc₁.totalGames <;> simp [h]
    simp only [setScore_nextServer_B_eq_A_iff, hB]
    cases sc₁.winner .B <;> cases sc₁.parity <;> simp

private lemma sum_setScore_thirdServer_eq_A (σ : Server) :
    (∑ sc₁ : SetScore, ∑ sc₂ : SetScore,
        if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) ∧
            sc₂.nextServer (sc₁.nextServer σ) = .A then
          setScoreDistOfProbs ga gb tA σ sc₁ *
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) =
      transRhoOfProbs ga gb tA σ := by
  let g : Server → Parity → ℝ := fun w₁ ℓ₂ ↦
    ∑ sc₂ : SetScore,
      if sc₂.winner (if ℓ₂ = .even then .A else .B) ≠ w₁ ∧ sc₂.parity = ℓ₂ then
        setScoreDistOfProbs ga gb tA (if ℓ₂ = .even then .A else .B) sc₂ else 0
  have hinner : ∀ sc₁ : SetScore,
      (∑ sc₂ : SetScore,
          if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) ∧
              sc₂.nextServer (sc₁.nextServer σ) = .A then
            setScoreDistOfProbs ga gb tA σ sc₁ *
              setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) =
        (if sc₁.nextServer σ = .A then
          setScoreDistOfProbs ga gb tA σ sc₁ * g (sc₁.winner σ) .even else 0) +
        (if sc₁.nextServer σ = .B then
          setScoreDistOfProbs ga gb tA σ sc₁ * g (sc₁.winner σ) .odd else 0) := by
    intro sc₁; have hAB : Server.A ≠ Server.B := by decide
    cases hns : sc₁.nextServer σ
    · simp only [↓reduceIte, hAB, add_zero, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sc₂ _ ↦ ?_; simp only [setScore_nextServer_A_eq_A_iff]
      by_cases h1 : sc₁.winner σ ≠ sc₂.winner .A <;> by_cases h2 : sc₂.parity = .even <;>
        simp [h1, h2, ne_comm]
    · simp only [↓reduceIte, hAB.symm, zero_add, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sc₂ _ ↦ ?_; simp only [setScore_nextServer_B_eq_A_iff]
      by_cases h1 : sc₁.winner σ ≠ sc₂.winner .B <;> by_cases h2 : sc₂.parity = .odd <;>
        simp [h1, h2, ne_comm]
  simp only [hinner, Finset.sum_add_distrib, sum_setScore_split_three_A]
  have hne : Parity.odd ≠ .even := by decide
  have hgAe : g .A .even = betaOfProbs ga gb tA .even := by
    simp only [g, ↓reduceIte, betaOfProbs_def]
    exact Finset.sum_congr rfl fun sc₂ _ ↦ by cases sc₂.winner .A <;> cases sc₂.parity <;> simp
  have hgBe : g .B .even = alphaOfProbs ga gb tA .even := by
    simp only [g, ↓reduceIte, alphaOfProbs_def]
    exact Finset.sum_congr rfl fun sc₂ _ ↦ by cases sc₂.winner .A <;> cases sc₂.parity <;> simp
  have hgAo : g .A .odd = deltaOfProbs ga gb tA .odd := by
    simp only [g, ite_eq_right hne, deltaOfProbs_def]
    exact Finset.sum_congr rfl fun sc₂ _ ↦ by cases sc₂.winner .B <;> cases sc₂.parity <;> simp
  have hgBo : g .B .odd = gammaOfProbs ga gb tA .odd := by
    simp only [g, ite_eq_right hne, gammaOfProbs_def]
    exact Finset.sum_congr rfl fun sc₂ _ ↦ by cases sc₂.winner .B <;> cases sc₂.parity <;> simp
  cases σ <;> simp only [transRhoOfProbs_A, transRhoOfProbs_B, hgAe, hgBe, hgAo, hgBo] <;> ring

/-- First-to-second set transition difference `q_A - q_B = (α_e - γ_o) + (β_e - δ_o)`. -/
theorem transQOfProbs_A_sub_B :
    transQOfProbs ga gb tA .A - transQOfProbs ga gb tA .B =
      (alphaOfProbs ga gb tA .even - gammaOfProbs ga gb tA .odd) +
        (betaOfProbs ga gb tA .even - deltaOfProbs ga gb tA .odd) := by
  rw [transQOfProbs_A, transQOfProbs_B]; ring

/-- Third-set transition difference `ρ_A - ρ_B = 2 * (α_e - γ_o) * (β_e - δ_o)`. -/
theorem transRhoOfProbs_A_sub_B :
    transRhoOfProbs ga gb tA .A - transRhoOfProbs ga gb tA .B =
      2 * (alphaOfProbs ga gb tA .even - gammaOfProbs ga gb tA .odd) *
        (betaOfProbs ga gb tA .even - deltaOfProbs ga gb tA .odd) := by
  have ha : alphaOfProbs ga gb tA .odd =
      setWinProbOfProbs ga gb tA .A - alphaOfProbs ga gb tA .even := by
    linarith [alphaOfProbs_even_add_odd ga gb tA]
  have hg : gammaOfProbs ga gb tA .even =
      setWinProbOfProbs ga gb tA .A - gammaOfProbs ga gb tA .odd := by
    linarith [gammaOfProbs_even_add_odd ga gb tA]
  have hb : betaOfProbs ga gb tA .odd =
      1 - setWinProbOfProbs ga gb tA .A - betaOfProbs ga gb tA .even := by
    linarith [betaOfProbs_even_add_odd ga gb tA]
  have hd : deltaOfProbs ga gb tA .even =
      1 - setWinProbOfProbs ga gb tA .A - deltaOfProbs ga gb tA .odd := by
    linarith [deltaOfProbs_even_add_odd ga gb tA]
  rw [transRhoOfProbs_A, transRhoOfProbs_B, ha, hg, hb, hd]; ring

end TransitionProbs

section TransitionMeasures

variable (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1) (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1)

private lemma real_setScorePMFOfProbs_winner_parity (σ target : Server) (ℓ : Parity) :
    (setScorePMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real
        {sc | sc.winner σ = target ∧ sc.parity = ℓ} =
      ∑ sc : SetScore,
        if sc.winner σ = target ∧ sc.parity = ℓ then setScoreDistOfProbs ga gb tA σ sc else 0 := by
  rw [real_pmf_toMeasure_setOf]; refine Finset.sum_congr rfl fun sc _ ↦ ?_
  rw [setScorePMFOfProbs_apply,
    ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc)]

/-- Measure bridge identifying `alphaOfProbs` with the `setScorePMFOfProbs` measure of
`{sc | sc.winner .A = .A ∧ sc.parity = ℓ}`. -/
lemma alphaOfProbs_eq_measure (ℓ : Parity) :
    (setScorePMFOfProbs ga gb tA hga hgb ht .A).toMeasure.real
        {sc | sc.winner .A = .A ∧ sc.parity = ℓ} = alphaOfProbs ga gb tA ℓ :=
  real_setScorePMFOfProbs_winner_parity ga gb tA hga hgb ht .A .A ℓ

/-- Measure bridge identifying `betaOfProbs` with the `setScorePMFOfProbs` measure of
`{sc | sc.winner .A = .B ∧ sc.parity = ℓ}`. -/
lemma betaOfProbs_eq_measure (ℓ : Parity) :
    (setScorePMFOfProbs ga gb tA hga hgb ht .A).toMeasure.real
        {sc | sc.winner .A = .B ∧ sc.parity = ℓ} = betaOfProbs ga gb tA ℓ :=
  real_setScorePMFOfProbs_winner_parity ga gb tA hga hgb ht .A .B ℓ

/-- Measure bridge identifying `gammaOfProbs` with the `setScorePMFOfProbs` measure of
`{sc | sc.winner .B = .A ∧ sc.parity = ℓ}`. -/
lemma gammaOfProbs_eq_measure (ℓ : Parity) :
    (setScorePMFOfProbs ga gb tA hga hgb ht .B).toMeasure.real
        {sc | sc.winner .B = .A ∧ sc.parity = ℓ} = gammaOfProbs ga gb tA ℓ :=
  real_setScorePMFOfProbs_winner_parity ga gb tA hga hgb ht .B .A ℓ

/-- Measure bridge identifying `deltaOfProbs` with the `setScorePMFOfProbs` measure of
`{sc | sc.winner .B = .B ∧ sc.parity = ℓ}`. -/
lemma deltaOfProbs_eq_measure (ℓ : Parity) :
    (setScorePMFOfProbs ga gb tA hga hgb ht .B).toMeasure.real
        {sc | sc.winner .B = .B ∧ sc.parity = ℓ} = deltaOfProbs ga gb tA ℓ :=
  real_setScorePMFOfProbs_winner_parity ga gb tA hga hgb ht .B .B ℓ

private lemma sum_setScore_filter_nonneg (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server)
    (P : SetScore → Prop) [DecidablePred P] :
    0 ≤ ∑ sc : SetScore, if P sc then setScoreDistOfProbs ga gb tA σ sc else 0 :=
  Finset.sum_nonneg fun sc _ ↦ by
    split_ifs
    · exact (isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc
    · exact le_rfl

private lemma sum_matchOutcome_firstTwo (σ : Server) (P₂ P₃ : SetScore → SetScore → Prop)
    [∀ sc₁ sc₂, Decidable (P₂ sc₁ sc₂)] [∀ sc₁ sc₂, Decidable (P₃ sc₁ sc₂)] :
    (∑ sc₁ : SetScore, ∑ sc₂ : SetScore,
        if P₂ sc₁ sc₂ then
          (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0) +
      (∑ sc₁ : SetScore, ∑ sc₂ : SetScore, ∑ sc₃ : SetScore,
        if P₃ sc₁ sc₂ then
          (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
      ∑ sc₁ : SetScore, ∑ sc₂ : SetScore,
        setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
          ((if P₂ sc₁ sc₂ ∧ sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then (1 : ℝ) else 0) +
            if P₃ sc₁ sc₂ ∧ sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then 1 else 0) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun sc₂ _ ↦ ?_
  rw [matchPMFOfProbs_toReal_twoSets]
  have h3 : (∑ sc₃ : SetScore, if P₃ sc₁ sc₂ then
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
      if P₃ sc₁ sc₂ ∧ sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
        setScoreDistOfProbs ga gb tA σ sc₁ *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0 := by
    by_cases h3p : P₃ sc₁ sc₂
    · by_cases hw : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ)
      · have hc : ∀ sc₃ : SetScore, (matchPMFOfProbs ga gb tA hga hgb ht σ
            (.threeSets sc₁ sc₂ sc₃)).toReal = setScoreDistOfProbs ga gb tA σ sc₁ *
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
            setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃ := fun sc₃ ↦ by
          rw [matchPMFOfProbs_toReal_threeSets, ite_eq_left hw]
        simp only [h3p, ↓reduceIte, hc, ← Finset.mul_sum, sum_setScoreDistOfProbs_uncond,
          mul_one]
        simp [hw]
      · simp [h3p, hw, matchPMFOfProbs_toReal_threeSets]
    · simp [h3p]
  rw [h3]
  by_cases h2p : P₂ sc₁ sc₂ <;> by_cases h3p : P₃ sc₁ sc₂ <;>
    by_cases hw : sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) <;> simp [h2p, h3p, hw]

/-- Measure bridge identifying `(matchPMFOfProbs ... σ).toMeasure.real {ω | ω.secondServer σ = .A}`
with `transQOfProbs ga gb tA σ`. -/
theorem transQOfProbs_eq_measure (σ : Server) :
    (matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {ω | ω.secondServer σ = .A} =
      transQOfProbs ga gb tA σ := by
  rw [real_pmf_toMeasure_setOf, sum_matchOutcome]
  have h1 : ∀ sc₁ sc₂, (if (MatchOutcome.twoSets sc₁ sc₂).secondServer σ = .A then
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0) =
      if sc₁.nextServer σ = .A then
        (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0 := fun _ _ ↦ rfl
  have h3 : ∀ sc₁ sc₂ sc₃, (if (MatchOutcome.threeSets sc₁ sc₂ sc₃).secondServer σ = .A then
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
      if sc₁.nextServer σ = .A then
        (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0 :=
    fun _ _ _ ↦ rfl
  simp_rw [h1, h3]
  rw [sum_matchOutcome_firstTwo ga gb tA hga hgb ht σ
    (fun sc₁ _ ↦ sc₁.nextServer σ = .A) (fun sc₁ _ ↦ sc₁.nextServer σ = .A)]
  refine Eq.trans ?_ (sum_setScore_nextServer_eq_A ga gb tA σ)
  refine Finset.sum_congr rfl fun sc₁ _ ↦ ?_
  have h2 : ∀ sc₂ : SetScore,
      setScoreDistOfProbs ga gb tA σ sc₁ * setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
          ((if sc₁.nextServer σ = .A ∧ sc₁.winner σ = sc₂.winner (sc₁.nextServer σ) then (1 : ℝ)
            else 0) +
            if sc₁.nextServer σ = .A ∧ sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then 1
            else 0) =
        (if sc₁.nextServer σ = .A then setScoreDistOfProbs ga gb tA σ sc₁ else 0) *
          setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ := fun sc₂ ↦ by
    by_cases hns : sc₁.nextServer σ = .A
    · rw [hns]; by_cases hw : sc₁.winner σ = sc₂.winner .A <;> simp [hw]
    · simp [hns]
  simp only [h2, ← Finset.mul_sum, sum_setScoreDistOfProbs_uncond, mul_one]

/-- Measure bridge identifying `(matchPMFOfProbs ... σ).toMeasure.real {ω | ω.numSets = 3 ∧
ω.thirdServer σ = .A}` with `transRhoOfProbs ga gb tA σ`. -/
theorem transRhoOfProbs_eq_measure (σ : Server) :
    (matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real
        {ω | ω.numSets = 3 ∧ ω.thirdServer σ = .A} =
      transRhoOfProbs ga gb tA σ := by
  rw [real_pmf_toMeasure_setOf, sum_matchOutcome]
  have h1 : ∀ sc₁ sc₂, (if (MatchOutcome.twoSets sc₁ sc₂).numSets = 3 ∧
        (MatchOutcome.twoSets sc₁ sc₂).thirdServer σ = .A then
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0) =
      if False then
        (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0 :=
    fun sc₁ sc₂ ↦ by simp
  have h3 : ∀ sc₁ sc₂ sc₃, (if (MatchOutcome.threeSets sc₁ sc₂ sc₃).numSets = 3 ∧
        (MatchOutcome.threeSets sc₁ sc₂ sc₃).thirdServer σ = .A then
      (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
      if sc₂.nextServer (sc₁.nextServer σ) = .A then
        (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0 :=
    fun sc₁ sc₂ sc₃ ↦ by simp
  simp_rw [h1, h3]
  rw [sum_matchOutcome_firstTwo ga gb tA hga hgb ht σ
    (fun _ _ ↦ False) (fun sc₁ sc₂ ↦ sc₂.nextServer (sc₁.nextServer σ) = .A)]
  refine Eq.trans ?_ (sum_setScore_thirdServer_eq_A ga gb tA σ)
  refine Finset.sum_congr rfl fun sc₁ _ ↦ Finset.sum_congr rfl fun sc₂ _ ↦ ?_
  by_cases hw : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) <;>
    by_cases h3 : sc₂.nextServer (sc₁.nextServer σ) = .A <;> simp [hw, h3]

/-- Conditional measure bridge for `q_σ = P(S₂ = A | S₁ = σ)` under `matchJointPMFOfProbs`. -/
theorem transQOfProbs_eq_cond_measure {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc 0 1) (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[{x | x.2.secondServer x.1 = .A} |
        {x | x.1 = σ}]).toReal =
      transQOfProbs ga gb tA σ := by
  rw [real_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
    (fun τ ω ↦ ω.secondServer τ = .A)]
  exact transQOfProbs_eq_measure ga gb tA hga hgb ht σ

/-- Conditional measure bridge for `ρ_σ = P(S₃ = A, N = 3 | S₁ = σ)` under
`matchJointPMFOfProbs`. -/
theorem transRhoOfProbs_eq_cond_measure {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc 0 1) (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[{x |
        x.2.numSets = 3 ∧ x.2.thirdServer x.1 = .A} | {x | x.1 = σ}]).toReal =
      transRhoOfProbs ga gb tA σ := by
  rw [real_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
    (fun τ ω ↦ ω.numSets = 3 ∧ ω.thirdServer τ = .A)]
  exact transRhoOfProbs_eq_measure ga gb tA hga hgb ht σ

end TransitionMeasures

end TransitionStructure

section MatchCountAndWinProb

private lemma sum_setScoreDistOfProbs_winner_eq (ga gb tA : ℝ) (τ target : Server) :
    (∑ sc : SetScore,
        if sc.winner τ = target then setScoreDistOfProbs ga gb tA τ sc else 0) =
      match target with
      | .A => setWinProbOfProbs ga gb tA .A
      | .B => 1 - setWinProbOfProbs ga gb tA .A := by
  cases target
  · cases τ
    · rw [← setWinProbOfProbs_def]
    · rw [← setWinProbOfProbs_def, setWinProbOfProbs_A_eq_B]
  · exact setScore_sum_winner_B_eq_one_sub ga gb tA τ

private lemma sum_setScore_opp_winners (ga gb tA : ℝ) (σ : Server) :
    (∑ sc₁ : SetScore, ∑ sc₂ : SetScore,
        if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ *
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) =
      2 * setWinProbOfProbs ga gb tA .A * (1 - setWinProbOfProbs ga gb tA .A) := by
  have hinner : ∀ sc₁ : SetScore,
      (∑ sc₂ : SetScore,
          if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
            setScoreDistOfProbs ga gb tA σ sc₁ *
              setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) =
        (if sc₁.winner σ = .A then
          setScoreDistOfProbs ga gb tA σ sc₁ * (1 - setWinProbOfProbs ga gb tA .A) else 0) +
        (if sc₁.winner σ = .B then
          setScoreDistOfProbs ga gb tA σ sc₁ * setWinProbOfProbs ga gb tA .A else 0) := by
    intro sc₁; have hAB : Server.A ≠ .B := by decide
    have hA_sub := sum_setScoreDistOfProbs_winner_eq ga gb tA (sc₁.nextServer σ) .A
    have hB_sub := sum_setScoreDistOfProbs_winner_eq ga gb tA (sc₁.nextServer σ) .B
    dsimp only at hA_sub hB_sub
    cases hw₁ : sc₁.winner σ
    · simp only [↓reduceIte, ite_eq_right hAB, add_zero]
      trans setScoreDistOfProbs ga gb tA σ sc₁ * ∑ sc₂ : SetScore,
          if sc₂.winner (sc₁.nextServer σ) = .B then
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sc₂ _ ↦ ?_
        cases sc₂.winner (sc₁.nextServer σ) <;> simp
      · rw [hB_sub]
    · simp only [ite_eq_right hAB.symm, ↓reduceIte, zero_add]
      trans setScoreDistOfProbs ga gb tA σ sc₁ * ∑ sc₂ : SetScore,
          if sc₂.winner (sc₁.nextServer σ) = .A then
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sc₂ _ ↦ ?_
        cases sc₂.winner (sc₁.nextServer σ) <;> simp
      · rw [hA_sub]
  simp only [hinner, Finset.sum_add_distrib]
  have hA_sum := sum_setScoreDistOfProbs_winner_eq ga gb tA σ .A
  have hB_sum := sum_setScoreDistOfProbs_winner_eq ga gb tA σ .B
  dsimp only at hA_sum hB_sum
  have hA : (∑ sc₁ : SetScore, if sc₁.winner σ = .A then
      setScoreDistOfProbs ga gb tA σ sc₁ * (1 - setWinProbOfProbs ga gb tA .A) else 0) =
      setWinProbOfProbs ga gb tA .A * (1 - setWinProbOfProbs ga gb tA .A) := by
    rw [← hA_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun sc₁ _ ↦ by split_ifs <;> ring
  have hB : (∑ sc₁ : SetScore, if sc₁.winner σ = .B then
      setScoreDistOfProbs ga gb tA σ sc₁ * setWinProbOfProbs ga gb tA .A else 0) =
      (1 - setWinProbOfProbs ga gb tA .A) * setWinProbOfProbs ga gb tA .A := by
    rw [← hB_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun sc₁ _ ↦ by split_ifs <;> ring
  rw [hA, hB]; ring

section MatchCountProbs

variable (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1) (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1)

/-- Expected number of sets played `E[N | S₁ = σ]` in a best-of-three match. -/
noncomputable def expectedNumSetsOfProbs (σ : Server) : ℝ :=
  ∫ ω, (ω.numSets : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure
/-- Unfolding formula for `Papers.arxiv_2605_04867.expectedNumSetsOfProbs`. -/
lemma expectedNumSetsOfProbs_def (σ : Server) :
    expectedNumSetsOfProbs ga gb tA hga hgb ht σ =
      ∫ ω, (ω.numSets : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure := rfl

/-- Closed form `E[N | S₁ = σ] = 2 + 2 * p * (1 - p)` for the expected number of sets played. -/
theorem expectedNumSetsOfProbs_eq (σ : Server) :
    expectedNumSetsOfProbs ga gb tA hga hgb ht σ =
      2 + 2 * setWinProbOfProbs ga gb tA .A * (1 - setWinProbOfProbs ga gb tA .A) := by
  rw [expectedNumSetsOfProbs_def]
  have hmatch :
      (∫ ω, (ω.numSets : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
        ∫ ω, ω.matchSum (fun _ _ ↦ (1 : ℝ)) σ
          ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_numSets σ ω).symm)
  rw [hmatch, integral_matchPMFOfProbs_matchSum_eq_eval ga gb tA hga hgb ht σ
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun τ ↦ by simp [sum_setScoreDistOfProbs_uncond])]
  simp only [mul_one, sum_setScoreDistOfProbs_uncond, sum_setScore_opp_winners]; ring

/-- Initial-server invariance of the expected number of sets: `E[N | S₁ = A] = E[N | S₁ = B]`. -/
theorem expectedNumSetsOfProbs_A_eq_B :
    expectedNumSetsOfProbs ga gb tA hga hgb ht .A =
      expectedNumSetsOfProbs ga gb tA hga hgb ht .B := by
  rw [expectedNumSetsOfProbs_eq, expectedNumSetsOfProbs_eq]

/-- Conditional invariance of `E[N | S₁ = σ]` under `ProbabilityTheory.cond`. -/
theorem expectedNumSetsOfProbs_cond_eq {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc 0 1) (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    (∫ x, (x.2.numSets : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[|{x | x.1 = σ}])) =
      expectedNumSetsOfProbs ga gb tA hga hgb ht σ :=
  integral_cond_matchJointPMFOfProbs ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ (fun ω ↦ (ω.numSets : ℝ))

/-- Expected number of sets started by player `A`, `M_σ = E[N_A | S₁ = σ]`, when `σ` serves
first. -/
noncomputable def expectedNumSetsStartedByAOfProbs (σ : Server) : ℝ :=
  ∫ ω, (ω.numSetsStartedByA σ : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure
/-- Unfolding formula for `Papers.arxiv_2605_04867.expectedNumSetsStartedByAOfProbs`. -/
lemma expectedNumSetsStartedByAOfProbs_def (σ : Server) :
    expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht σ =
      ∫ ω, (ω.numSetsStartedByA σ : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure := rfl

private lemma expectedNumSetsStartedByAOfProbs_eq_add (σ : Server) :
    expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht σ =
      (if σ = .A then (1 : ℝ) else 0) + transQOfProbs ga gb tA σ +
        transRhoOfProbs ga gb tA σ := by
  rw [expectedNumSetsStartedByAOfProbs_def]
  have hmatch : (∫ ω, (ω.numSetsStartedByA σ : ℝ)
        ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
      ∫ ω, ω.matchSum (fun τ _ ↦ if τ = .A then (1 : ℝ) else 0) σ
        ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_numSetsStartedByA σ ω).symm)
  rw [hmatch, integral_matchPMFOfProbs_matchSum_eq_eval ga gb tA hga hgb ht σ
    (fun τ _ ↦ if τ = .A then (1 : ℝ) else 0) (fun τ ↦ if τ = .A then 1 else 0) (fun τ ↦ by
      rw [← Finset.mul_sum, sum_setScoreDistOfProbs_uncond, mul_one]),
    ← sum_setScore_nextServer_eq_A ga gb tA σ, ← sum_setScore_thirdServer_eq_A ga gb tA σ]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun sc₁ _ ↦ by split_ifs <;> ring
  · refine Finset.sum_congr rfl fun sc₁ _ ↦ Finset.sum_congr rfl fun sc₂ _ ↦ ?_
    by_cases hw : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) <;>
      by_cases h3s : sc₂.nextServer (sc₁.nextServer σ) = .A <;> simp [hw, h3s]

/-- Formula `M_A = 1 + q_A + ρ_A` for the expected number of sets started by `A` when `A` serves
first. -/
theorem expectedNumSetsStartedByAOfProbs_A_eq :
    expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .A =
      1 + transQOfProbs ga gb tA .A + transRhoOfProbs ga gb tA .A := by
  simpa using expectedNumSetsStartedByAOfProbs_eq_add ga gb tA hga hgb ht .A

/-- Formula `M_B = q_B + ρ_B` for the expected number of sets started by `A` when `B` serves
first. -/
theorem expectedNumSetsStartedByAOfProbs_B_eq :
    expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .B =
      transQOfProbs ga gb tA .B + transRhoOfProbs ga gb tA .B := by
  simpa using expectedNumSetsStartedByAOfProbs_eq_add ga gb tA hga hgb ht .B

/-- Difference formula `M_A - M_B = 1 + x + y + 2 * x * y`, where `x = α_e - γ_o` and
`y = β_e - δ_o`. -/
theorem expectedNumSetsStartedByAOfProbs_sub_eq :
    let x := alphaOfProbs ga gb tA .even - gammaOfProbs ga gb tA .odd
    let y := betaOfProbs ga gb tA .even - deltaOfProbs ga gb tA .odd
    expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .A -
        expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .B =
      1 + x + y + 2 * x * y := by
  rw [expectedNumSetsStartedByAOfProbs_A_eq, expectedNumSetsStartedByAOfProbs_B_eq]
  rw [show 1 + transQOfProbs ga gb tA .A + transRhoOfProbs ga gb tA .A -
      (transQOfProbs ga gb tA .B + transRhoOfProbs ga gb tA .B) =
      1 + (transQOfProbs ga gb tA .A - transQOfProbs ga gb tA .B) +
        (transRhoOfProbs ga gb tA .A - transRhoOfProbs ga gb tA .B) by ring,
    transQOfProbs_A_sub_B, transRhoOfProbs_A_sub_B]; ring

/-- Best-of-three match-win probability formula `p ^ 2 * (3 - 2 * p)` for player `A`, where
`p = setWinProbOfProbs ga gb tA .A`. -/
theorem matchWinProbOfProbs_eq (σ : Server) :
    (matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {ω | ω.winner σ = .A} =
      setWinProbOfProbs ga gb tA .A ^ 2 * (3 - 2 * setWinProbOfProbs ga gb tA .A) := by
  rw [real_pmf_toMeasure_setOf, sum_matchOutcome]
  have hterm : ∀ sc₁ sc₂ : SetScore,
      (if (MatchOutcome.twoSets sc₁ sc₂).winner σ = .A then
        (matchPMFOfProbs ga gb tA hga hgb ht σ (.twoSets sc₁ sc₂)).toReal else 0) =
        (if sc₁.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc₁ else 0) *
          (if sc₂.winner (sc₁.nextServer σ) = .A then
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) := fun sc₁ sc₂ ↦ by
    rw [matchPMFOfProbs_toReal_twoSets]
    cases ha : sc₁.winner σ <;> cases hb : sc₂.winner (sc₁.nextServer σ) <;>
      simp [MatchOutcome.winner_def, ha, hb]
  have hsum12 : ∀ sc₁ sc₂ : SetScore,
      (∑ sc₃ : SetScore,
          if (MatchOutcome.threeSets sc₁ sc₂ sc₃).winner σ = .A then
            (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
        (if sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ) then
          setScoreDistOfProbs ga gb tA σ sc₁ *
            setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ else 0) *
          setWinProbOfProbs ga gb tA .A := fun sc₁ sc₂ ↦ by
    by_cases hne : sc₁.winner σ ≠ sc₂.winner (sc₁.nextServer σ)
    · have hc : ∀ sc₃ : SetScore,
          (if (MatchOutcome.threeSets sc₁ sc₂ sc₃).winner σ = .A then
            (matchPMFOfProbs ga gb tA hga hgb ht σ (.threeSets sc₁ sc₂ sc₃)).toReal else 0) =
            setScoreDistOfProbs ga gb tA σ sc₁ *
              setScoreDistOfProbs ga gb tA (sc₁.nextServer σ) sc₂ *
              (if sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = .A then
                setScoreDistOfProbs ga gb tA (sc₂.nextServer (sc₁.nextServer σ)) sc₃ else 0) :=
        fun sc₃ ↦ by
          rw [matchPMFOfProbs_toReal_threeSets, ite_eq_left hne]
          simp only [MatchOutcome.winner_threeSets_eq_A_iff hne]
          by_cases h3a : sc₃.winner (sc₂.nextServer (sc₁.nextServer σ)) = .A
          · simp [h3a]
          · simp [h3a]
      simp only [hc, ← Finset.mul_sum, sum_setScoreDistOfProbs_winner_eq, ite_eq_left hne]
    · simp [matchPMFOfProbs_toReal_threeSets, hne]
  simp only [hterm, ← Finset.mul_sum, sum_setScoreDistOfProbs_winner_eq, ← Finset.sum_mul,
    hsum12, sum_setScore_opp_winners]; ring

/-- Initial-server invariance of the best-of-three match-win probability for player `A`. -/
theorem matchWinProbOfProbs_A_eq_B :
    (matchPMFOfProbs ga gb tA hga hgb ht .A).toMeasure.real {ω | ω.winner .A = .A} =
      (matchPMFOfProbs ga gb tA hga hgb ht .B).toMeasure.real {ω | ω.winner .B = .A} := by
  rw [matchWinProbOfProbs_eq, matchWinProbOfProbs_eq]

/-- Conditional best-of-three match-win probability formula under `ProbabilityTheory.cond`. -/
theorem matchWinProbOfProbs_cond_eq {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Icc 0 1) (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀).toMeasure[{x | x.2.winner x.1 = .A} |
        {x | x.1 = σ}]).toReal =
      setWinProbOfProbs ga gb tA .A ^ 2 * (3 - 2 * setWinProbOfProbs ga gb tA .A) := by
  rw [real_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht hπ₀ hπ₀_ioo σ
    (fun τ ω ↦ ω.winner τ = .A)]
  exact matchWinProbOfProbs_eq ga gb tA hga hgb ht σ

end MatchCountProbs

private lemma one_add_add_add_two_mul_pos {p x y : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : |x| ≤ p) (hy : |y| ≤ 1 - p) : 0 < 1 + x + y + 2 * x * y := by
  have hx' := abs_le.mp hx; have hy' := abs_le.mp hy
  have hp0 : 0 < p := hp.1; have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  rcases le_total 0 (1 + 2 * y) with hy_mid | hy_mid
  · have hstep1 : 1 - p + (1 - 2 * p) * y ≤ 1 + x + y + 2 * x * y := by nlinarith [hx'.1, hy_mid]
    rcases le_total (2 * p) 1 with hp_half | hp_half
    · have h12p : 0 ≤ 1 - 2 * p := sub_nonneg.mpr hp_half
      have hcorner : 2 * p * (1 - p) ≤ 1 - p + (1 - 2 * p) * y := by nlinarith [hy'.1, h12p]
      have hpos : 0 < 2 * p * (1 - p) := by positivity
      linarith
    · have h12p : 1 - 2 * p ≤ 0 := sub_nonpos.mpr hp_half
      have hcorner : 2 * (1 - p) ^ 2 ≤ 1 - p + (1 - 2 * p) * y := by nlinarith [hy'.2, h12p]
      have hpos : 0 < 2 * (1 - p) ^ 2 := by positivity
      linarith
  · have hstep1 : 1 + p + (1 + 2 * p) * y ≤ 1 + x + y + 2 * x * y := by nlinarith [hx'.2, hy_mid]
    have h12p : 0 < 1 + 2 * p := by linarith
    have hcorner : 2 * p ^ 2 ≤ 1 + p + (1 + 2 * p) * y := by nlinarith [hy'.1, h12p]
    have hpos : 0 < 2 * p ^ 2 := by positivity
    linarith

/-- Strict positivity of the server-`A` set-count gap `0 < M_A - M_B` whenever
`ga, gb ∈ (0, 1)` and `tA ∈ [0, 1]`. -/
theorem expectedNumSetsStartedByAOfProbs_sub_pos {ga gb tA : ℝ}
    (hga : ga ∈ Set.Ioo 0 1) (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1) :
    0 < expectedNumSetsStartedByAOfProbs ga gb tA
        (Set.Ioo_subset_Icc_self hga) (Set.Ioo_subset_Icc_self hgb) ht .A -
      expectedNumSetsStartedByAOfProbs ga gb tA
        (Set.Ioo_subset_Icc_self hga) (Set.Ioo_subset_Icc_self hgb) ht .B := by
  have hnn := sum_setScore_filter_nonneg ga gb tA (Set.Ioo_subset_Icc_self hga)
    (Set.Ioo_subset_Icc_self hgb) ht
  rw [expectedNumSetsStartedByAOfProbs_sub_eq]
  have hp := setWinProbOfProbs_mem_Ioo hga hgb ht .A
  have hx : |alphaOfProbs ga gb tA .even - gammaOfProbs ga gb tA .odd| ≤
      setWinProbOfProbs ga gb tA .A := by
    have h1 : 0 ≤ alphaOfProbs ga gb tA .even := hnn .A _
    have h2 : 0 ≤ alphaOfProbs ga gb tA .odd := hnn .A _
    have h3 : 0 ≤ gammaOfProbs ga gb tA .even := hnn .B _
    have h4 : 0 ≤ gammaOfProbs ga gb tA .odd := hnn .B _
    rw [abs_le]; constructor <;>
      linarith [alphaOfProbs_even_add_odd ga gb tA, gammaOfProbs_even_add_odd ga gb tA]
  have hy : |betaOfProbs ga gb tA .even - deltaOfProbs ga gb tA .odd| ≤
      1 - setWinProbOfProbs ga gb tA .A := by
    have h1 : 0 ≤ betaOfProbs ga gb tA .even := hnn .A _
    have h2 : 0 ≤ betaOfProbs ga gb tA .odd := hnn .A _
    have h3 : 0 ≤ deltaOfProbs ga gb tA .even := hnn .B _
    have h4 : 0 ≤ deltaOfProbs ga gb tA .odd := hnn .B _
    rw [abs_le]; constructor <;>
      linarith [betaOfProbs_even_add_odd ga gb tA, deltaOfProbs_even_add_odd ga gb tA]
  exact one_add_add_add_two_mul_pos hp hx hy

/-- Conditional version of `0 < M_A - M_B` under `ProbabilityTheory.cond`. -/
theorem expectedNumSetsStartedByAOfProbs_cond_sub_pos {ga gb tA π₀ : ℝ}
    (hga : ga ∈ Set.Ioo 0 1) (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1)
    (hπ₀ : π₀ ∈ Set.Icc 0 1) (hπ₀_ioo : π₀ ∈ Set.Ioo 0 1) :
    let hga_icc := Set.Ioo_subset_Icc_self hga
    let hgb_icc := Set.Ioo_subset_Icc_self hgb
    0 < (∫ x, (x.2.numSetsStartedByA x.1 : ℝ)
          ∂((matchJointPMFOfProbs ga gb tA hga_icc hgb_icc ht π₀ hπ₀).toMeasure[|{x |
            x.1 = .A}])) -
        (∫ x, (x.2.numSetsStartedByA x.1 : ℝ)
          ∂((matchJointPMFOfProbs ga gb tA hga_icc hgb_icc ht π₀ hπ₀).toMeasure[|{x |
            x.1 = .B}])) := by
  dsimp only
  rw [integral_cond_matchJointPMFOfProbs_prod ga gb tA _ _ ht hπ₀ hπ₀_ioo .A
      (fun τ ω ↦ (ω.numSetsStartedByA τ : ℝ)),
    integral_cond_matchJointPMFOfProbs_prod ga gb tA _ _ ht hπ₀ hπ₀_ioo .B
      (fun τ ω ↦ (ω.numSetsStartedByA τ : ℝ))]
  exact expectedNumSetsStartedByAOfProbs_sub_pos hga hgb ht

end MatchCountAndWinProb

end Papers.arxiv_2605_04867

end
