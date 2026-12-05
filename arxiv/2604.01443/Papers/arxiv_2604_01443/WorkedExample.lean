module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nidhish Shah, Shaurjya Mandal, Asfandyar
   Azhar, "All Substitution Is Local", arXiv:2604.01443 (v1), https://arxiv.org/abs/2604.01443.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01443.Interaction

/-!
# Worked Example: Three Regimes and Ray Phase Transition

This module formalizes the three-state, three-action worked example of Section 4 of Nidhish Shah,
Shaurjya Mandal, and Asfandyar Azhar, *"All Substitution Is Local"* (`arXiv:2604.01443v1`), built
on top of `Papers.arxiv_2604_01443.Interaction`:

1. **Decision problem parameters**: the $3 \times 3$ reward matrix
   `Papers.arxiv_2604_01443.exampleReward`, binary observation channels
   `Papers.arxiv_2604_01443.exampleChannelI` and `Papers.arxiv_2604_01443.exampleChannelJ`, and
   their conditionally independent joint channel
   `Papers.arxiv_2604_01443.exampleJointChannel`.
2. **Three marked beliefs**: `Papers.arxiv_2604_01443.beliefOne` ($b_1$, interior
   complementarity), `Papers.arxiv_2604_01443.beliefTwo` ($b_2$, boundary complementarity), and
   `Papers.arxiv_2604_01443.beliefThree` ($b_3$, substitution on a decision boundary), together
   with exact marginal probabilities, Bayesian posteriors, decision-region memberships, Values of
   Information, conditional Values of Information, complement forces, substitute forces, and
   second-order interactions $\Delta\mathrm{VoI}$.
3. **PWLC specificity**: distinct posteriors under channel $i$ at $b_1$ yield a strictly positive
   Jensen gap for the strictly convex squared Euclidean norm
   `Papers.arxiv_2604_01443.jensenGap_sqNorm_exampleChannelI_beliefOne_pos`, contrasting with the
   vanishing substitute force on the affine patch $\mathcal{D}_2$.
4. **Ray phase transition**: along `Papers.arxiv_2604_01443.rayBelief`
   $b(t) = (1/4 + t, 1/6, 7/12 - t)$, closed-form piecewise-linear formulas for the complement and
   substitute forces pinpoint the exact interaction boundary $t = 73/708$ strictly before the
   decision boundary $t = 7/60$ (with the kink in the complement force occurring at $t = 17/180$).

## Main declarations

- `Papers.arxiv_2604_01443.exampleReward`, `Papers.arxiv_2604_01443.exampleChannelI`,
  `Papers.arxiv_2604_01443.exampleChannelJ`, `Papers.arxiv_2604_01443.exampleJointChannel`,
  `Papers.arxiv_2604_01443.isCondIndep_exampleJointChannel`.
- `Papers.arxiv_2604_01443.beliefOne`, `Papers.arxiv_2604_01443.beliefTwo`,
  `Papers.arxiv_2604_01443.beliefThree` and their `IsProbDist` witnesses.
- Exact evaluations at `beliefOne`, `beliefTwo`, and `beliefThree` (`voi_exampleChannelI_belief*`,
  `voi_exampleChannelJ_belief*`, `expectedCondVoI_belief*`, `complementForce_belief*`,
  `substituteForce_belief*`, `deltaVoI_belief*`).
- `Papers.arxiv_2604_01443.totalPosterior_exampleChannelI_beliefOne_ne`,
  `Papers.arxiv_2604_01443.jensenGap_sqNorm_exampleChannelI_beliefOne_pos`.
- `Papers.arxiv_2604_01443.rayBelief`,
  `Papers.arxiv_2604_01443.complementForce_rayBelief_eq_of_le`,
  `Papers.arxiv_2604_01443.complementForce_rayBelief_eq`,
  `Papers.arxiv_2604_01443.substituteForce_rayBelief_eq`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_eq_of_le`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_eq`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_interactionBoundary`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_pos_of_nonneg_lt`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_pos_of_lt`,
  `Papers.arxiv_2604_01443.deltaVoI_rayBelief_neg_of_gt`,
  `Papers.arxiv_2604_01443.interactionBoundary_lt_decisionBoundary`.

## Source correspondence

- `chapters/illustration.tex`:
  `\label{sec:example}`,
  `\label{fig:ray}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open PaperLib.ProbabilityTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2604_01443

/-! ### Private `Fin 2` and `Fin 3` case-splitting helpers -/

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma sup'_univ_three (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (max_le ?_ (max_le ?_ ?_))
  · fin_cases a
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  · exact Finset.le_sup' f (Finset.mem_univ 0)
  · exact Finset.le_sup' f (Finset.mem_univ 1)
  · exact Finset.le_sup' f (Finset.mem_univ 2)

/-! ### Decision problem parameters -/

/-- The $3 \times 3$ reward matrix $R(a, s)$ with specialized actions $a_0, a_1$ and safe action
$a_2$. -/
def exampleReward (a s : Fin 3) : ℝ :=
  match a, s with
  | 0, 0 => 12
  | 0, 1 => 0
  | 0, 2 => 3
  | 1, 0 => 0
  | 1, 1 => 12
  | 1, 2 => 3
  | 2, 0 => 3
  | 2, 1 => 3
  | 2, 2 => 9

/-- Unfolding formula for `exampleReward`. -/
lemma exampleReward_def :
    exampleReward =
      (fun a s : Fin 3 ↦
        match a, s with
        | 0, 0 => 12
        | 0, 1 => 0
        | 0, 2 => 3
        | 1, 0 => 0
        | 1, 1 => 12
        | 1, 2 => 3
        | 2, 0 => 3
        | 2, 1 => 3
        | 2, 2 => 9) :=
  rfl

/-- Observation channel $i$ partially identifying state $0$. -/
noncomputable def exampleChannelI : ObsChannel (Fin 3) (Fin 2) where
  prob s o :=
    match s, o with
    | 0, 0 => 3 / 4
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => 3 / 4
    | 2, 0 => 1 / 4
    | 2, 1 => 3 / 4
  nonneg := by
    refine forall_fin_three (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    all_goals norm_num
  sum_eq_one := by
    refine forall_fin_three ?_ ?_ ?_
    all_goals rw [Fin.sum_univ_two]; norm_num

/-- Unfolding formula for `exampleChannelI`. -/
lemma exampleChannelI_def :
    exampleChannelI =
      { prob := fun s o ↦
          match s, o with
          | 0, 0 => 3 / 4
          | 0, 1 => 1 / 4
          | 1, 0 => 1 / 4
          | 1, 1 => 3 / 4
          | 2, 0 => 1 / 4
          | 2, 1 => 3 / 4
        nonneg := exampleChannelI.nonneg
        sum_eq_one := exampleChannelI.sum_eq_one } :=
  rfl

/-- Observation channel $j$ partially identifying state $1$. -/
noncomputable def exampleChannelJ : ObsChannel (Fin 3) (Fin 2) where
  prob s o :=
    match s, o with
    | 0, 0 => 1 / 4
    | 0, 1 => 3 / 4
    | 1, 0 => 3 / 4
    | 1, 1 => 1 / 4
    | 2, 0 => 1 / 4
    | 2, 1 => 3 / 4
  nonneg := by
    refine forall_fin_three (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    all_goals norm_num
  sum_eq_one := by
    refine forall_fin_three ?_ ?_ ?_
    all_goals rw [Fin.sum_univ_two]; norm_num

/-- Unfolding formula for `exampleChannelJ`. -/
lemma exampleChannelJ_def :
    exampleChannelJ =
      { prob := fun s o ↦
          match s, o with
          | 0, 0 => 1 / 4
          | 0, 1 => 3 / 4
          | 1, 0 => 3 / 4
          | 1, 1 => 1 / 4
          | 2, 0 => 1 / 4
          | 2, 1 => 3 / 4
        nonneg := exampleChannelJ.nonneg
        sum_eq_one := exampleChannelJ.sum_eq_one } :=
  rfl

/-- Conditionally independent joint observation channel formed from `exampleChannelI` and
`exampleChannelJ`. -/
noncomputable def exampleJointChannel : ObsChannel (Fin 3) (Fin 2 × Fin 2) :=
  exampleChannelI.prod exampleChannelJ

/-- Unfolding formula for `exampleJointChannel`. -/
lemma exampleJointChannel_def :
    exampleJointChannel = exampleChannelI.prod exampleChannelJ :=
  rfl

/-- The joint observation channel `exampleJointChannel` is conditionally independent given the
state. -/
lemma isCondIndep_exampleJointChannel : exampleJointChannel.IsCondIndep := by
  rw [exampleJointChannel_def]
  exact ObsChannel.isCondIndep_prod exampleChannelI exampleChannelJ

/-! ### Private evaluation formulas on `Fin 3` -/

private lemma exampleReward_00 : exampleReward 0 0 = 12 := rfl
private lemma exampleReward_01 : exampleReward 0 1 = 0 := rfl
private lemma exampleReward_02 : exampleReward 0 2 = 3 := rfl
private lemma exampleReward_10 : exampleReward 1 0 = 0 := rfl
private lemma exampleReward_11 : exampleReward 1 1 = 12 := rfl
private lemma exampleReward_12 : exampleReward 1 2 = 3 := rfl
private lemma exampleReward_20 : exampleReward 2 0 = 3 := rfl
private lemma exampleReward_21 : exampleReward 2 1 = 3 := rfl
private lemma exampleReward_22 : exampleReward 2 2 = 9 := rfl

private lemma exampleChannelI_00 : exampleChannelI.prob 0 0 = 3 / 4 := rfl
private lemma exampleChannelI_01 : exampleChannelI.prob 0 1 = 1 / 4 := rfl
private lemma exampleChannelI_10 : exampleChannelI.prob 1 0 = 1 / 4 := rfl
private lemma exampleChannelI_11 : exampleChannelI.prob 1 1 = 3 / 4 := rfl
private lemma exampleChannelI_20 : exampleChannelI.prob 2 0 = 1 / 4 := rfl
private lemma exampleChannelI_21 : exampleChannelI.prob 2 1 = 3 / 4 := rfl

private lemma exampleChannelJ_00 : exampleChannelJ.prob 0 0 = 1 / 4 := rfl
private lemma exampleChannelJ_01 : exampleChannelJ.prob 0 1 = 3 / 4 := rfl
private lemma exampleChannelJ_10 : exampleChannelJ.prob 1 0 = 3 / 4 := rfl
private lemma exampleChannelJ_11 : exampleChannelJ.prob 1 1 = 1 / 4 := rfl
private lemma exampleChannelJ_20 : exampleChannelJ.prob 2 0 = 1 / 4 := rfl
private lemma exampleChannelJ_21 : exampleChannelJ.prob 2 1 = 3 / 4 := rfl

private lemma expectedReward_exampleReward_zero (b : Fin 3 → ℝ) :
    expectedReward exampleReward 0 b = 12 * b 0 + 3 * b 2 := by
  rw [expectedReward_def, Fin.sum_univ_three, exampleReward_00, exampleReward_01, exampleReward_02]
  ring

private lemma expectedReward_exampleReward_one (b : Fin 3 → ℝ) :
    expectedReward exampleReward 1 b = 12 * b 1 + 3 * b 2 := by
  rw [expectedReward_def, Fin.sum_univ_three, exampleReward_10, exampleReward_11, exampleReward_12]
  ring

private lemma expectedReward_exampleReward_two (b : Fin 3 → ℝ) :
    expectedReward exampleReward 2 b = 3 * b 0 + 3 * b 1 + 9 * b 2 := by
  rw [expectedReward_def, Fin.sum_univ_three, exampleReward_20, exampleReward_21, exampleReward_22]

private lemma optimalValue_exampleReward (b : Fin 3 → ℝ) :
    optimalValue exampleReward b =
      max (12 * b 0 + 3 * b 2) (max (12 * b 1 + 3 * b 2) (3 * b 0 + 3 * b 1 + 9 * b 2)) := by
  rw [optimalValue_def, sup'_univ_three, expectedReward_exampleReward_zero,
    expectedReward_exampleReward_one, expectedReward_exampleReward_two]

private lemma postValue_fin3_fin2 {b : Fin 3 → ℝ} (hb : ∀ s, 0 ≤ b s)
    (k : ObsChannel (Fin 3) (Fin 2)) :
    postValue exampleReward k b =
      max (12 * k.prob 0 0 * b 0 + 3 * k.prob 2 0 * b 2)
        (max (12 * k.prob 1 0 * b 1 + 3 * k.prob 2 0 * b 2)
          (3 * k.prob 0 0 * b 0 + 3 * k.prob 1 0 * b 1 + 9 * k.prob 2 0 * b 2)) +
      max (12 * k.prob 0 1 * b 0 + 3 * k.prob 2 1 * b 2)
        (max (12 * k.prob 1 1 * b 1 + 3 * k.prob 2 1 * b 2)
          (3 * k.prob 0 1 * b 0 + 3 * k.prob 1 1 * b 1 + 9 * k.prob 2 1 * b 2)) := by
  rw [postValue_eq_postValuePWLC exampleReward k hb, postValuePWLC_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three, sup'_univ_three, exampleReward_00, exampleReward_01,
    exampleReward_02, exampleReward_10, exampleReward_11, exampleReward_12, exampleReward_20,
    exampleReward_21, exampleReward_22]
  ring_nf

private lemma postValue_exampleChannelI {b : Fin 3 → ℝ} (hb : ∀ s, 0 ≤ b s) :
    postValue exampleReward exampleChannelI b =
      max (9 * b 0 + 3 / 4 * b 2)
        (max (3 * b 1 + 3 / 4 * b 2) (9 / 4 * b 0 + 3 / 4 * b 1 + 9 / 4 * b 2)) +
      max (3 * b 0 + 9 / 4 * b 2)
        (max (9 * b 1 + 9 / 4 * b 2) (3 / 4 * b 0 + 9 / 4 * b 1 + 27 / 4 * b 2)) := by
  rw [postValue_fin3_fin2 hb, exampleChannelI_00, exampleChannelI_01, exampleChannelI_10,
    exampleChannelI_11, exampleChannelI_20, exampleChannelI_21]
  norm_num

private lemma postValue_exampleChannelJ {b : Fin 3 → ℝ} (hb : ∀ s, 0 ≤ b s) :
    postValue exampleReward exampleChannelJ b =
      max (3 * b 0 + 3 / 4 * b 2)
        (max (9 * b 1 + 3 / 4 * b 2) (3 / 4 * b 0 + 9 / 4 * b 1 + 9 / 4 * b 2)) +
      max (9 * b 0 + 9 / 4 * b 2)
        (max (3 * b 1 + 9 / 4 * b 2) (9 / 4 * b 0 + 3 / 4 * b 1 + 27 / 4 * b 2)) := by
  rw [postValue_fin3_fin2 hb, exampleChannelJ_00, exampleChannelJ_01, exampleChannelJ_10,
    exampleChannelJ_11, exampleChannelJ_20, exampleChannelJ_21]
  norm_num

private lemma postValue_exampleJointChannel {b : Fin 3 → ℝ} (hb : ∀ s, 0 ≤ b s) :
    postValue exampleReward (exampleChannelI.prod exampleChannelJ) b =
      (max (9 / 4 * b 0 + 3 / 16 * b 2)
        (max (9 / 4 * b 1 + 3 / 16 * b 2) (9 / 16 * b 0 + 9 / 16 * b 1 + 9 / 16 * b 2)) +
      max (27 / 4 * b 0 + 9 / 16 * b 2)
        (max (3 / 4 * b 1 + 9 / 16 * b 2) (27 / 16 * b 0 + 3 / 16 * b 1 + 27 / 16 * b 2))) +
      (max (3 / 4 * b 0 + 9 / 16 * b 2)
        (max (27 / 4 * b 1 + 9 / 16 * b 2) (3 / 16 * b 0 + 27 / 16 * b 1 + 27 / 16 * b 2)) +
      max (9 / 4 * b 0 + 27 / 16 * b 2)
        (max (9 / 4 * b 1 + 27 / 16 * b 2)
          (9 / 16 * b 0 + 9 / 16 * b 1 + 81 / 16 * b 2))) := by
  rw [postValue_eq_postValuePWLC exampleReward (exampleChannelI.prod exampleChannelJ) hb,
    postValuePWLC_def, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  simp only [ObsChannel.prod_prob_apply, Fin.sum_univ_three, sup'_univ_three,
    exampleReward_00, exampleReward_01, exampleReward_02, exampleReward_10, exampleReward_11,
    exampleReward_12, exampleReward_20, exampleReward_21, exampleReward_22,
    exampleChannelI_00, exampleChannelI_01, exampleChannelI_10, exampleChannelI_11,
    exampleChannelI_20, exampleChannelI_21, exampleChannelJ_00, exampleChannelJ_01,
    exampleChannelJ_10, exampleChannelJ_11, exampleChannelJ_20, exampleChannelJ_21]
  norm_num

private lemma expectedCondVoI_eq_postValue_sub {b : Fin 3 → ℝ} (hb : IsProbDist b) :
    expectedPost (valueOfInfo exampleReward exampleChannelJ) b exampleChannelI =
      postValue exampleReward (exampleChannelI.prod exampleChannelJ) b -
        postValue exampleReward exampleChannelI b := by
  have hexp : expectedPost (valueOfInfo exampleReward exampleChannelJ) b exampleChannelI =
      expectedPost (postValue exampleReward exampleChannelJ) b exampleChannelI -
        expectedPost (priorValue exampleReward) b exampleChannelI := by
    rw [← expectedPost_sub]
    congr 1
    funext p
    exact voi_eq_postValue_sub_priorValue exampleReward exampleChannelJ p
  have hprior : expectedPost (priorValue exampleReward) b exampleChannelI =
      postValue exampleReward exampleChannelI b := rfl
  rw [hexp, expectedPost_postValue_eq_expectedPost_prod exampleReward exampleChannelI
    exampleChannelJ hb, ← postValue_def exampleReward (exampleChannelI.prod exampleChannelJ) b,
    hprior]

private lemma complementForce_eq_postValue_sub {b : Fin 3 → ℝ} (hb : IsProbDist b) :
    complementForce exampleReward exampleChannelI exampleChannelJ b =
      postValue exampleReward (exampleChannelI.prod exampleChannelJ) b -
        postValue exampleReward exampleChannelJ b := by
  rw [complementForce_eq_jensenGap exampleReward exampleChannelI exampleChannelJ hb, jensenGap_def,
    expectedPost_postValue_eq_expectedPost_prod exampleReward exampleChannelI exampleChannelJ hb,
    ← postValue_def exampleReward (exampleChannelI.prod exampleChannelJ) b]

/-! ### Three marked beliefs -/

/-- First marked prior belief $b_1 = (1/11, 2/11, 8/11)$ in the interior of $\mathcal{D}_2$. -/
noncomputable def beliefOne : Fin 3 → ℝ :=
  ![1 / 11, 2 / 11, 8 / 11]

/-- Unfolding formula for `beliefOne`. -/
lemma beliefOne_def :
    beliefOne = ![1 / 11, 2 / 11, 8 / 11] :=
  rfl

/-- `beliefOne` is a probability distribution on $\mathrm{Fin}\,3$. -/
lemma isProbDist_beliefOne : IsProbDist beliefOne := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
  all_goals norm_num [beliefOne_def]

/-- Second marked prior belief $b_2 = (1/4, 1/6, 7/12)$ near the $\mathcal{D}_0 / \mathcal{D}_2$
boundary. -/
noncomputable def beliefTwo : Fin 3 → ℝ :=
  ![1 / 4, 1 / 6, 7 / 12]

/-- Unfolding formula for `beliefTwo`. -/
lemma beliefTwo_def :
    beliefTwo = ![1 / 4, 1 / 6, 7 / 12] :=
  rfl

/-- `beliefTwo` is a probability distribution on $\mathrm{Fin}\,3$. -/
lemma isProbDist_beliefTwo : IsProbDist beliefTwo := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
  all_goals norm_num [beliefTwo_def]

/-- Third marked prior belief $b_3 = (5/12, 5/12, 1/6)$ on the $\mathcal{D}_0 / \mathcal{D}_1$
decision boundary. -/
noncomputable def beliefThree : Fin 3 → ℝ :=
  ![5 / 12, 5 / 12, 1 / 6]

/-- Unfolding formula for `beliefThree`. -/
lemma beliefThree_def :
    beliefThree = ![5 / 12, 5 / 12, 1 / 6] :=
  rfl

/-- `beliefThree` is a probability distribution on $\mathrm{Fin}\,3$. -/
lemma isProbDist_beliefThree : IsProbDist beliefThree := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
  all_goals norm_num [beliefThree_def]

/-! ### Interior complementarity at `beliefOne` -/

/-- The prior belief `beliefOne` lies in the strict interior decision region
`interiorDecisionRegion exampleReward 2`. -/
lemma beliefOne_mem_interiorDecisionRegion :
    beliefOne ∈ interiorDecisionRegion exampleReward 2 := by
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_beliefOne, forall_fin_three (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ (h rfl).elim)⟩
  · rw [expectedReward_exampleReward_zero, expectedReward_exampleReward_two]
    norm_num [beliefOne_def]
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_two]
    norm_num [beliefOne_def]

/-- Marginal probability of outcome $0$ under `exampleChannelI` at `beliefOne`. -/
lemma marginalProb_exampleChannelI_beliefOne_zero :
    marginalProb beliefOne exampleChannelI 0 = 13 / 44 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_00, exampleChannelI_10,
    exampleChannelI_20]
  norm_num [beliefOne_def]

/-- Marginal probability of outcome $1$ under `exampleChannelI` at `beliefOne`. -/
lemma marginalProb_exampleChannelI_beliefOne_one :
    marginalProb beliefOne exampleChannelI 1 = 31 / 44 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_01, exampleChannelI_11,
    exampleChannelI_21]
  norm_num [beliefOne_def]

/-- Bayesian posterior of `beliefOne` given outcome $0$ of `exampleChannelI`. -/
lemma posterior_exampleChannelI_beliefOne_zero
    (h : marginalProb beliefOne exampleChannelI 0 ≠ 0) :
    discretePosterior beliefOne exampleChannelI 0 h = ![3 / 13, 2 / 13, 8 / 13] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefOne_zero]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_00]; norm_num [beliefOne_def]
  · rw [exampleChannelI_10]; norm_num [beliefOne_def]
  · rw [exampleChannelI_20]; norm_num [beliefOne_def]

/-- Bayesian posterior of `beliefOne` given outcome $1$ of `exampleChannelI`. -/
lemma posterior_exampleChannelI_beliefOne_one
    (h : marginalProb beliefOne exampleChannelI 1 ≠ 0) :
    discretePosterior beliefOne exampleChannelI 1 h = ![1 / 31, 6 / 31, 24 / 31] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefOne_one]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_01]; norm_num [beliefOne_def]
  · rw [exampleChannelI_11]; norm_num [beliefOne_def]
  · rw [exampleChannelI_21]; norm_num [beliefOne_def]

/-- Every positive-probability posterior of `exampleChannelI` at `beliefOne` stays inside
`decisionRegion exampleReward 2`. -/
lemma forall_posterior_exampleChannelI_beliefOne_mem :
    ∀ o (h : marginalProb beliefOne exampleChannelI o ≠ 0),
      discretePosterior beliefOne exampleChannelI o h ∈ decisionRegion exampleReward 2 := by
  refine forall_fin_two (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [mem_decisionRegion_iff]
    refine ⟨isProbDist_discretePosterior isProbDist_beliefOne.nonneg exampleChannelI 0 h,
      forall_fin_three ?_ ?_ le_rfl⟩
    · rw [posterior_exampleChannelI_beliefOne_zero h, expectedReward_exampleReward_zero,
        expectedReward_exampleReward_two]
      norm_num
    · rw [posterior_exampleChannelI_beliefOne_zero h, expectedReward_exampleReward_one,
        expectedReward_exampleReward_two]
      norm_num
  · rw [mem_decisionRegion_iff]
    refine ⟨isProbDist_discretePosterior isProbDist_beliefOne.nonneg exampleChannelI 1 h,
      forall_fin_three ?_ ?_ le_rfl⟩
    · rw [posterior_exampleChannelI_beliefOne_one h, expectedReward_exampleReward_zero,
        expectedReward_exampleReward_two]
      norm_num
    · rw [posterior_exampleChannelI_beliefOne_one h, expectedReward_exampleReward_one,
        expectedReward_exampleReward_two]
      norm_num

/-- Channel $i$ has zero Value of Information at `beliefOne`. -/
theorem voi_exampleChannelI_beliefOne :
    valueOfInfo exampleReward exampleChannelI beliefOne = 0 :=
  voi_eq_zero_of_forall_posterior_mem exampleReward exampleChannelI isProbDist_beliefOne 2
    forall_posterior_exampleChannelI_beliefOne_mem

/-- Channel $j$ has Value of Information $3/44$ at `beliefOne`. -/
theorem voi_exampleChannelJ_beliefOne :
    valueOfInfo exampleReward exampleChannelJ beliefOne = 3 / 44 := by
  rw [valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelJ isProbDist_beliefOne.nonneg, optimalValue_exampleReward]
  norm_num [beliefOne_def]

/-- After observing channel $i$, the expected Value of Information of channel $j$ rises to
$15/176$ at `beliefOne`. -/
theorem expectedCondVoI_beliefOne :
    expectedPost (valueOfInfo exampleReward exampleChannelJ) beliefOne exampleChannelI =
      15 / 176 := by
  rw [expectedCondVoI_eq_postValue_sub isProbDist_beliefOne,
    postValue_exampleJointChannel isProbDist_beliefOne.nonneg,
    postValue_exampleChannelI isProbDist_beliefOne.nonneg]
  norm_num [beliefOne_def]

/-- The complement force between channels $i$ and $j$ at `beliefOne` equals $3/176$. -/
theorem complementForce_beliefOne :
    complementForce exampleReward exampleChannelI exampleChannelJ beliefOne = 3 / 176 := by
  rw [complementForce_eq_postValue_sub isProbDist_beliefOne,
    postValue_exampleJointChannel isProbDist_beliefOne.nonneg,
    postValue_exampleChannelJ isProbDist_beliefOne.nonneg]
  norm_num [beliefOne_def]

/-- The substitute force of channel $i$ vanishes at `beliefOne`. -/
theorem substituteForce_beliefOne :
    substituteForce exampleReward exampleChannelI beliefOne = 0 :=
  substituteForce_eq_zero_of_forall_posterior_mem exampleReward exampleChannelI
    isProbDist_beliefOne 2 forall_posterior_exampleChannelI_beliefOne_mem

/-- The second-order interaction $\Delta\mathrm{VoI}(j \mid i, b_1)$ at `beliefOne` equals
$3/176$. -/
theorem deltaVoI_beliefOne :
    deltaVoI exampleReward exampleChannelI exampleChannelJ beliefOne = 3 / 176 := by
  rw [bregman_decomposition exampleReward exampleChannelI exampleChannelJ isProbDist_beliefOne,
    complementForce_beliefOne, substituteForce_beliefOne, sub_zero]

/-- Channels $i$ and $j$ are strict complements at `beliefOne`. -/
theorem deltaVoI_beliefOne_pos :
    0 < deltaVoI exampleReward exampleChannelI exampleChannelJ beliefOne := by
  have hnonneg : 0 ≤ deltaVoI exampleReward exampleChannelI exampleChannelJ beliefOne :=
    interior_complementarity exampleReward exampleChannelI exampleChannelJ isProbDist_beliefOne 2
      forall_posterior_exampleChannelI_beliefOne_mem
  have hne : deltaVoI exampleReward exampleChannelI exampleChannelJ beliefOne ≠ 0 := by
    rw [deltaVoI_beliefOne]
    norm_num
  exact lt_of_le_of_ne hnonneg hne.symm

/-! ### Boundary complementarity at `beliefTwo` -/

/-- The prior belief `beliefTwo` lies in the strict interior decision region
`interiorDecisionRegion exampleReward 2`. -/
lemma beliefTwo_mem_interiorDecisionRegion :
    beliefTwo ∈ interiorDecisionRegion exampleReward 2 := by
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_beliefTwo, forall_fin_three (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ (h rfl).elim)⟩
  · rw [expectedReward_exampleReward_zero, expectedReward_exampleReward_two]
    norm_num [beliefTwo_def]
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_two]
    norm_num [beliefTwo_def]

private lemma marginalProb_exampleChannelI_beliefTwo_zero :
    marginalProb beliefTwo exampleChannelI 0 = 3 / 8 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_00, exampleChannelI_10,
    exampleChannelI_20]
  norm_num [beliefTwo_def]

private lemma marginalProb_exampleChannelI_beliefTwo_one :
    marginalProb beliefTwo exampleChannelI 1 = 5 / 8 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_01, exampleChannelI_11,
    exampleChannelI_21]
  norm_num [beliefTwo_def]

private lemma posterior_exampleChannelI_beliefTwo_zero
    (h : marginalProb beliefTwo exampleChannelI 0 ≠ 0) :
    discretePosterior beliefTwo exampleChannelI 0 h = ![1 / 2, 1 / 9, 7 / 18] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefTwo_zero]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_00]; norm_num [beliefTwo_def]
  · rw [exampleChannelI_10]; norm_num [beliefTwo_def]
  · rw [exampleChannelI_20]; norm_num [beliefTwo_def]

private lemma posterior_exampleChannelI_beliefTwo_one
    (h : marginalProb beliefTwo exampleChannelI 1 ≠ 0) :
    discretePosterior beliefTwo exampleChannelI 1 h = ![1 / 10, 1 / 5, 7 / 10] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefTwo_one]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_01]; norm_num [beliefTwo_def]
  · rw [exampleChannelI_11]; norm_num [beliefTwo_def]
  · rw [exampleChannelI_21]; norm_num [beliefTwo_def]

/-- Observing outcome $0$ under channel $i$ at `beliefTwo` crosses the decision boundary into
`interiorDecisionRegion exampleReward 0`. -/
lemma posterior_exampleChannelI_beliefTwo_zero_mem :
    ∀ h, discretePosterior beliefTwo exampleChannelI 0 h ∈
      interiorDecisionRegion exampleReward 0 := by
  intro h
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_discretePosterior isProbDist_beliefTwo.nonneg exampleChannelI 0 h,
    forall_fin_three (fun ha ↦ (ha rfl).elim) (fun _ ↦ ?_) (fun _ ↦ ?_)⟩
  · rw [posterior_exampleChannelI_beliefTwo_zero h, expectedReward_exampleReward_one,
      expectedReward_exampleReward_zero]
    norm_num
  · rw [posterior_exampleChannelI_beliefTwo_zero h, expectedReward_exampleReward_two,
      expectedReward_exampleReward_zero]
    norm_num

/-- Observing outcome $1$ under channel $i$ at `beliefTwo` keeps the posterior inside
`interiorDecisionRegion exampleReward 2`. -/
lemma posterior_exampleChannelI_beliefTwo_one_mem :
    ∀ h, discretePosterior beliefTwo exampleChannelI 1 h ∈
      interiorDecisionRegion exampleReward 2 := by
  intro h
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_discretePosterior isProbDist_beliefTwo.nonneg exampleChannelI 1 h,
    forall_fin_three (fun _ ↦ ?_) (fun _ ↦ ?_) (fun ha ↦ (ha rfl).elim)⟩
  · rw [posterior_exampleChannelI_beliefTwo_one h, expectedReward_exampleReward_zero,
      expectedReward_exampleReward_two]
    norm_num
  · rw [posterior_exampleChannelI_beliefTwo_one h, expectedReward_exampleReward_one,
      expectedReward_exampleReward_two]
    norm_num

/-- Channel $i$ has Value of Information $11/16$ at `beliefTwo`. -/
theorem voi_exampleChannelI_beliefTwo :
    valueOfInfo exampleReward exampleChannelI beliefTwo = 11 / 16 := by
  rw [valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelI isProbDist_beliefTwo.nonneg, optimalValue_exampleReward]
  norm_num [beliefTwo_def]

/-- Channel $j$ has Value of Information $1/16$ at `beliefTwo`. -/
theorem voi_exampleChannelJ_beliefTwo :
    valueOfInfo exampleReward exampleChannelJ beliefTwo = 1 / 16 := by
  rw [valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelJ isProbDist_beliefTwo.nonneg, optimalValue_exampleReward]
  norm_num [beliefTwo_def]

/-- After observing channel $i$, the expected Value of Information of channel $j$ rises to $9/64$
at `beliefTwo`. -/
theorem expectedCondVoI_beliefTwo :
    expectedPost (valueOfInfo exampleReward exampleChannelJ) beliefTwo exampleChannelI =
      9 / 64 := by
  rw [expectedCondVoI_eq_postValue_sub isProbDist_beliefTwo,
    postValue_exampleJointChannel isProbDist_beliefTwo.nonneg,
    postValue_exampleChannelI isProbDist_beliefTwo.nonneg]
  norm_num [beliefTwo_def]

/-- The complement force between channels $i$ and $j$ at `beliefTwo` equals $49/64$. -/
theorem complementForce_beliefTwo :
    complementForce exampleReward exampleChannelI exampleChannelJ beliefTwo = 49 / 64 := by
  rw [complementForce_eq_postValue_sub isProbDist_beliefTwo,
    postValue_exampleJointChannel isProbDist_beliefTwo.nonneg,
    postValue_exampleChannelJ isProbDist_beliefTwo.nonneg]
  norm_num [beliefTwo_def]

/-- The substitute force of channel $i$ at `beliefTwo` equals $11/16$. -/
theorem substituteForce_beliefTwo :
    substituteForce exampleReward exampleChannelI beliefTwo = 11 / 16 := by
  rw [substituteForce_eq_voi exampleReward exampleChannelI isProbDist_beliefTwo,
    voi_exampleChannelI_beliefTwo]

/-- The second-order interaction $\Delta\mathrm{VoI}(j \mid i, b_2)$ at `beliefTwo` equals
$5/64$. -/
theorem deltaVoI_beliefTwo :
    deltaVoI exampleReward exampleChannelI exampleChannelJ beliefTwo = 5 / 64 := by
  rw [bregman_decomposition exampleReward exampleChannelI exampleChannelJ isProbDist_beliefTwo,
    complementForce_beliefTwo, substituteForce_beliefTwo]
  norm_num

/-- Channels $i$ and $j$ exhibit boundary complementarity at `beliefTwo`. -/
theorem deltaVoI_beliefTwo_pos :
    0 < deltaVoI exampleReward exampleChannelI exampleChannelJ beliefTwo := by
  rw [deltaVoI_beliefTwo]
  norm_num

/-! ### Substitution at `beliefThree` -/

/-- The boundary belief `beliefThree` lies in `decisionRegion exampleReward 0`. -/
lemma beliefThree_mem_decisionRegion_zero :
    beliefThree ∈ decisionRegion exampleReward 0 := by
  rw [mem_decisionRegion_iff]
  refine ⟨isProbDist_beliefThree, forall_fin_three le_rfl ?_ ?_⟩
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_zero]
    norm_num [beliefThree_def]
  · rw [expectedReward_exampleReward_two, expectedReward_exampleReward_zero]
    norm_num [beliefThree_def]

/-- The boundary belief `beliefThree` also lies in `decisionRegion exampleReward 1`. -/
lemma beliefThree_mem_decisionRegion_one :
    beliefThree ∈ decisionRegion exampleReward 1 := by
  rw [mem_decisionRegion_iff]
  refine ⟨isProbDist_beliefThree, forall_fin_three ?_ le_rfl ?_⟩
  · rw [expectedReward_exampleReward_zero, expectedReward_exampleReward_one]
    norm_num [beliefThree_def]
  · rw [expectedReward_exampleReward_two, expectedReward_exampleReward_one]
    norm_num [beliefThree_def]

private lemma marginalProb_exampleChannelI_beliefThree_zero :
    marginalProb beliefThree exampleChannelI 0 = 11 / 24 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_00, exampleChannelI_10,
    exampleChannelI_20]
  norm_num [beliefThree_def]

private lemma marginalProb_exampleChannelI_beliefThree_one :
    marginalProb beliefThree exampleChannelI 1 = 13 / 24 := by
  rw [marginalProb_def, Fin.sum_univ_three, exampleChannelI_01, exampleChannelI_11,
    exampleChannelI_21]
  norm_num [beliefThree_def]

private lemma posterior_exampleChannelI_beliefThree_zero
    (h : marginalProb beliefThree exampleChannelI 0 ≠ 0) :
    discretePosterior beliefThree exampleChannelI 0 h = ![15 / 22, 5 / 22, 1 / 11] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefThree_zero]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_00]; norm_num [beliefThree_def]
  · rw [exampleChannelI_10]; norm_num [beliefThree_def]
  · rw [exampleChannelI_20]; norm_num [beliefThree_def]

private lemma posterior_exampleChannelI_beliefThree_one
    (h : marginalProb beliefThree exampleChannelI 1 ≠ 0) :
    discretePosterior beliefThree exampleChannelI 1 h = ![5 / 26, 15 / 26, 3 / 13] := by
  funext s
  rw [discretePosterior_apply, marginalProb_exampleChannelI_beliefThree_one]
  revert s
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleChannelI_01]; norm_num [beliefThree_def]
  · rw [exampleChannelI_11]; norm_num [beliefThree_def]
  · rw [exampleChannelI_21]; norm_num [beliefThree_def]

/-- Observing outcome $0$ under channel $i$ at `beliefThree` moves the posterior into
`interiorDecisionRegion exampleReward 0`. -/
lemma posterior_exampleChannelI_beliefThree_zero_mem :
    ∀ h, discretePosterior beliefThree exampleChannelI 0 h ∈
      interiorDecisionRegion exampleReward 0 := by
  intro h
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_discretePosterior isProbDist_beliefThree.nonneg exampleChannelI 0 h,
    forall_fin_three (fun ha ↦ (ha rfl).elim) (fun _ ↦ ?_) (fun _ ↦ ?_)⟩
  · rw [posterior_exampleChannelI_beliefThree_zero h, expectedReward_exampleReward_one,
      expectedReward_exampleReward_zero]
    norm_num
  · rw [posterior_exampleChannelI_beliefThree_zero h, expectedReward_exampleReward_two,
      expectedReward_exampleReward_zero]
    norm_num

/-- Observing outcome $1$ under channel $i$ at `beliefThree` moves the posterior into
`interiorDecisionRegion exampleReward 1`. -/
lemma posterior_exampleChannelI_beliefThree_one_mem :
    ∀ h, discretePosterior beliefThree exampleChannelI 1 h ∈
      interiorDecisionRegion exampleReward 1 := by
  intro h
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_discretePosterior isProbDist_beliefThree.nonneg exampleChannelI 1 h,
    forall_fin_three (fun _ ↦ ?_) (fun ha ↦ (ha rfl).elim) (fun _ ↦ ?_)⟩
  · rw [posterior_exampleChannelI_beliefThree_one h, expectedReward_exampleReward_zero,
      expectedReward_exampleReward_one]
    norm_num
  · rw [posterior_exampleChannelI_beliefThree_one h, expectedReward_exampleReward_two,
      expectedReward_exampleReward_one]
    norm_num

/-- Channel $i$ has Value of Information $5/2$ at `beliefThree`. -/
theorem voi_exampleChannelI_beliefThree :
    valueOfInfo exampleReward exampleChannelI beliefThree = 5 / 2 := by
  rw [valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelI isProbDist_beliefThree.nonneg, optimalValue_exampleReward]
  norm_num [beliefThree_def]

/-- Channel $j$ has Value of Information $5/2$ at `beliefThree`. -/
theorem voi_exampleChannelJ_beliefThree :
    valueOfInfo exampleReward exampleChannelJ beliefThree = 5 / 2 := by
  rw [valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelJ isProbDist_beliefThree.nonneg, optimalValue_exampleReward]
  norm_num [beliefThree_def]

/-- After observing channel $i$, the expected Value of Information of channel $j$ drops to $3/32$
at `beliefThree`. -/
theorem expectedCondVoI_beliefThree :
    expectedPost (valueOfInfo exampleReward exampleChannelJ) beliefThree exampleChannelI =
      3 / 32 := by
  rw [expectedCondVoI_eq_postValue_sub isProbDist_beliefThree,
    postValue_exampleJointChannel isProbDist_beliefThree.nonneg,
    postValue_exampleChannelI isProbDist_beliefThree.nonneg]
  norm_num [beliefThree_def]

/-- The complement force between channels $i$ and $j$ at `beliefThree` equals $3/32$. -/
theorem complementForce_beliefThree :
    complementForce exampleReward exampleChannelI exampleChannelJ beliefThree = 3 / 32 := by
  rw [complementForce_eq_postValue_sub isProbDist_beliefThree,
    postValue_exampleJointChannel isProbDist_beliefThree.nonneg,
    postValue_exampleChannelJ isProbDist_beliefThree.nonneg]
  norm_num [beliefThree_def]

/-- The substitute force of channel $i$ at `beliefThree` equals $5/2$. -/
theorem substituteForce_beliefThree :
    substituteForce exampleReward exampleChannelI beliefThree = 5 / 2 := by
  rw [substituteForce_eq_voi exampleReward exampleChannelI isProbDist_beliefThree,
    voi_exampleChannelI_beliefThree]

/-- The second-order interaction $\Delta\mathrm{VoI}(j \mid i, b_3)$ at `beliefThree` equals
$-77/32$. -/
theorem deltaVoI_beliefThree :
    deltaVoI exampleReward exampleChannelI exampleChannelJ beliefThree = -77 / 32 := by
  rw [bregman_decomposition exampleReward exampleChannelI exampleChannelJ isProbDist_beliefThree,
    complementForce_beliefThree, substituteForce_beliefThree]
  norm_num

/-- Channels $i$ and $j$ are substitutes at `beliefThree`. -/
theorem deltaVoI_beliefThree_neg :
    deltaVoI exampleReward exampleChannelI exampleChannelJ beliefThree < 0 := by
  rw [deltaVoI_beliefThree]
  norm_num

/-! ### Piecewise-linear convexity specificity -/

/-- At `beliefOne`, the two posterior beliefs induced by channel $i$ are distinct. -/
theorem totalPosterior_exampleChannelI_beliefOne_ne :
    totalPosterior beliefOne exampleChannelI 0 ≠
      totalPosterior beliefOne exampleChannelI 1 := by
  have h0 : marginalProb beliefOne exampleChannelI 0 ≠ 0 := by
    rw [marginalProb_exampleChannelI_beliefOne_zero]
    norm_num
  have h1 : marginalProb beliefOne exampleChannelI 1 ≠ 0 := by
    rw [marginalProb_exampleChannelI_beliefOne_one]
    norm_num
  intro heq
  have hcoord := congrFun heq 0
  rw [totalPosterior_of_ne_zero h0, totalPosterior_of_ne_zero h1,
    posterior_exampleChannelI_beliefOne_zero h0,
    posterior_exampleChannelI_beliefOne_one h1] at hcoord
  norm_num at hcoord

/-- Unlike the piecewise-affine optimal value function on $\mathcal{D}_2$, the strictly convex
squared Euclidean norm has strictly positive Jensen gap under channel $i$ at `beliefOne`. -/
theorem jensenGap_sqNorm_exampleChannelI_beliefOne_pos :
    0 < jensenGap (fun b : Fin 3 → ℝ ↦ ∑ s, b s ^ 2) beliefOne exampleChannelI := by
  have h0 : marginalProb beliefOne exampleChannelI 0 ≠ 0 := by
    rw [marginalProb_exampleChannelI_beliefOne_zero]
    norm_num
  have h1 : marginalProb beliefOne exampleChannelI 1 ≠ 0 := by
    rw [marginalProb_exampleChannelI_beliefOne_one]
    norm_num
  rw [jensenGap_def, expectedPost_def, Fin.sum_univ_two,
    totalPosterior_of_ne_zero h0, totalPosterior_of_ne_zero h1,
    marginalProb_exampleChannelI_beliefOne_zero, marginalProb_exampleChannelI_beliefOne_one,
    posterior_exampleChannelI_beliefOne_zero h0, posterior_exampleChannelI_beliefOne_one h1]
  simp only [Fin.sum_univ_three]
  norm_num [beliefOne_def]

/-! ### Phase transition along the ray `rayBelief` -/

/-- Parameterized ray $b(t) = (1/4 + t, 1/6, 7/12 - t)$ walking from `beliefTwo` toward the
$\mathcal{D}_0 / \mathcal{D}_2$ decision boundary. -/
noncomputable def rayBelief (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 4 + t, 1 / 6, 7 / 12 - t]

/-- Unfolding formula for `rayBelief`. -/
lemma rayBelief_def (t : ℝ) :
    rayBelief t = ![1 / 4 + t, 1 / 6, 7 / 12 - t] :=
  rfl

/-- For every $t \in [0, 7/12]$, `rayBelief t` is a probability distribution on
$\mathrm{Fin}\,3$. -/
lemma isProbDist_rayBelief {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 12) :
    IsProbDist (rayBelief t) := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
  · simp [rayBelief_def]; linarith
  · simp [rayBelief_def]
  · simp [rayBelief_def]; linarith
  · simp [rayBelief_def]; ring

/-- At $t = 0$, `rayBelief 0` recovers `beliefTwo`. -/
lemma rayBelief_zero : rayBelief 0 = beliefTwo := by
  funext s
  revert s
  refine forall_fin_three ?_ ?_ ?_
  all_goals norm_num [rayBelief_def, beliefTwo_def]

private lemma rayBelief_apply_zero (t : ℝ) : rayBelief t 0 = 1 / 4 + t := rfl
private lemma rayBelief_apply_one (t : ℝ) : rayBelief t 1 = 1 / 6 := rfl
private lemma rayBelief_apply_two (t : ℝ) : rayBelief t 2 = 7 / 12 - t := rfl

/-- For every $t \in [0, 7/60)$, `rayBelief t` lies in the strict interior decision region
`interiorDecisionRegion exampleReward 2`. -/
lemma rayBelief_mem_interiorDecisionRegion_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 7 / 60) :
    rayBelief t ∈ interiorDecisionRegion exampleReward 2 := by
  rw [mem_interiorDecisionRegion_iff]
  refine ⟨isProbDist_rayBelief ht0 (by linarith),
    forall_fin_three (fun _ ↦ ?_) (fun _ ↦ ?_) (fun ha ↦ (ha rfl).elim)⟩
  · rw [expectedReward_exampleReward_zero, expectedReward_exampleReward_two,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    linarith
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_two,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    linarith

/-- At $t = 7/60$, `rayBelief (7/60)` hits the shared decision boundary of actions $2$ and $0$. -/
lemma rayBelief_decisionBoundary_mem :
    rayBelief (7 / 60) ∈ decisionRegion exampleReward 2 ∧
      rayBelief (7 / 60) ∈ decisionRegion exampleReward 0 := by
  have hprob : IsProbDist (rayBelief (7 / 60)) :=
    isProbDist_rayBelief (by norm_num) (by norm_num)
  refine ⟨(mem_decisionRegion_iff _ _ _).mpr ⟨hprob, forall_fin_three ?_ ?_ le_rfl⟩,
    (mem_decisionRegion_iff _ _ _).mpr ⟨hprob, forall_fin_three le_rfl ?_ ?_⟩⟩
  · rw [expectedReward_exampleReward_zero, expectedReward_exampleReward_two,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    norm_num
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_two,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    norm_num
  · rw [expectedReward_exampleReward_one, expectedReward_exampleReward_zero,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    norm_num
  · rw [expectedReward_exampleReward_two, expectedReward_exampleReward_zero,
      rayBelief_apply_zero, rayBelief_apply_one, rayBelief_apply_two]
    norm_num

private lemma postValue_joint_rayBelief {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 60) :
    postValue exampleReward (exampleChannelI.prod exampleChannelJ) (rayBelief t) =
      469 / 64 + (51 / 16) * t := by
  have hb := isProbDist_rayBelief ht0 (by linarith)
  rw [postValue_exampleJointChannel hb.nonneg, rayBelief_apply_zero, rayBelief_apply_one,
    rayBelief_apply_two]
  have h00_12 : 9 / 4 * (1 / 6 : ℝ) + 3 / 16 * (7 / 12 - t) ≤
      9 / 16 * (1 / 4 + t) + 9 / 16 * (1 / 6) + 9 / 16 * (7 / 12 - t) := by linarith
  have h00_02 : 9 / 16 * (1 / 4 + t) + 9 / 16 * (1 / 6) + 9 / 16 * (7 / 12 - t) ≤
      9 / 4 * (1 / 4 + t) + 3 / 16 * (7 / 12 - t) := by linarith
  have h01_12 : 3 / 4 * (1 / 6 : ℝ) + 9 / 16 * (7 / 12 - t) ≤
      27 / 16 * (1 / 4 + t) + 3 / 16 * (1 / 6) + 27 / 16 * (7 / 12 - t) := by linarith
  have h01_02 : 27 / 16 * (1 / 4 + t) + 3 / 16 * (1 / 6) + 27 / 16 * (7 / 12 - t) ≤
      27 / 4 * (1 / 4 + t) + 9 / 16 * (7 / 12 - t) := by linarith
  have h10_12 : 3 / 16 * (1 / 4 + t) + 27 / 16 * (1 / 6) + 27 / 16 * (7 / 12 - t) ≤
      27 / 4 * (1 / 6) + 9 / 16 * (7 / 12 - t) := by linarith
  have h10_01 : 3 / 4 * (1 / 4 + t) + 9 / 16 * (7 / 12 - t) ≤
      27 / 4 * (1 / 6) + 9 / 16 * (7 / 12 - t) := by linarith
  have h11_12 : 9 / 4 * (1 / 6 : ℝ) + 27 / 16 * (7 / 12 - t) ≤
      9 / 16 * (1 / 4 + t) + 9 / 16 * (1 / 6) + 81 / 16 * (7 / 12 - t) := by linarith
  have h11_02 : 9 / 4 * (1 / 4 + t) + 27 / 16 * (7 / 12 - t) ≤
      9 / 16 * (1 / 4 + t) + 9 / 16 * (1 / 6) + 81 / 16 * (7 / 12 - t) := by linarith
  rw [max_eq_right h00_12, max_eq_left h00_02, max_eq_right h01_12, max_eq_left h01_02,
    max_eq_left h10_12, max_eq_right h10_01, max_eq_right h11_12, max_eq_right h11_02]
  ring

private lemma postValue_channelJ_rayBelief_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 180) :
    postValue exampleReward exampleChannelJ (rayBelief t) = 105 / 16 - (21 / 4) * t := by
  have hb := isProbDist_rayBelief ht0 (by linarith)
  rw [postValue_exampleChannelJ hb.nonneg, rayBelief_apply_zero, rayBelief_apply_one,
    rayBelief_apply_two]
  have h0_12 : 3 / 4 * (1 / 4 + t) + 9 / 4 * (1 / 6) + 9 / 4 * (7 / 12 - t) ≤
      9 * (1 / 6) + 3 / 4 * (7 / 12 - t) := by linarith
  have h0_01 : 3 * (1 / 4 + t) + 3 / 4 * (7 / 12 - t) ≤
      9 * (1 / 6) + 3 / 4 * (7 / 12 - t) := by linarith
  have h1_12 : 3 * (1 / 6 : ℝ) + 9 / 4 * (7 / 12 - t) ≤
      9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) := by linarith
  have h1_02 : 9 * (1 / 4 + t) + 9 / 4 * (7 / 12 - t) ≤
      9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) := by linarith
  rw [max_eq_left h0_12, max_eq_right h0_01, max_eq_right h1_12, max_eq_right h1_02]
  ring

private lemma postValue_channelJ_rayBelief_of_ge {t : ℝ} (ht0 : 17 / 180 ≤ t) (ht1 : t ≤ 7 / 60) :
    postValue exampleReward exampleChannelJ (rayBelief t) = 11 / 2 + 6 * t := by
  have hb := isProbDist_rayBelief (by linarith) (by linarith)
  rw [postValue_exampleChannelJ hb.nonneg, rayBelief_apply_zero, rayBelief_apply_one,
    rayBelief_apply_two]
  have h0_12 : 3 / 4 * (1 / 4 + t) + 9 / 4 * (1 / 6) + 9 / 4 * (7 / 12 - t) ≤
      9 * (1 / 6) + 3 / 4 * (7 / 12 - t) := by linarith
  have h0_01 : 3 * (1 / 4 + t) + 3 / 4 * (7 / 12 - t) ≤
      9 * (1 / 6) + 3 / 4 * (7 / 12 - t) := by linarith
  have h1_12 : 3 * (1 / 6 : ℝ) + 9 / 4 * (7 / 12 - t) ≤
      9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) := by linarith
  have h1_02 : 9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) ≤
      9 * (1 / 4 + t) + 9 / 4 * (7 / 12 - t) := by linarith
  rw [max_eq_left h0_12, max_eq_right h0_01, max_eq_right h1_12, max_eq_left h1_02]
  ring

/-- On the initial segment $t \in [0, 17/180]$ before the kink in channel $j$'s post-observation
value, the complement force along `rayBelief` grows linearly as $49/64 + (135/16)t$. -/
theorem complementForce_rayBelief_eq_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 180) :
    complementForce exampleReward exampleChannelI exampleChannelJ (rayBelief t) =
      49 / 64 + (135 / 16) * t := by
  have hb := isProbDist_rayBelief ht0 (by linarith)
  rw [complementForce_eq_postValue_sub hb, postValue_joint_rayBelief ht0 (by linarith),
    postValue_channelJ_rayBelief_of_le ht0 ht1]
  ring

/-- On $t \in [17/180, 7/60]$, the complement force along `rayBelief` decreases linearly as
$117/64 - (45/16)t$. -/
theorem complementForce_rayBelief_eq {t : ℝ} (ht0 : 17 / 180 ≤ t) (ht1 : t ≤ 7 / 60) :
    complementForce exampleReward exampleChannelI exampleChannelJ (rayBelief t) =
      117 / 64 - (45 / 16) * t := by
  have hb := isProbDist_rayBelief (by linarith) (by linarith)
  rw [complementForce_eq_postValue_sub hb, postValue_joint_rayBelief (by linarith) ht1,
    postValue_channelJ_rayBelief_of_ge ht0 ht1]
  ring

/-- On $t \in [0, 7/60]$, the substitute force of channel $i$ along `rayBelief` increases linearly
as $11/16 + (33/4)t$. -/
theorem substituteForce_rayBelief_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 60) :
    substituteForce exampleReward exampleChannelI (rayBelief t) = 11 / 16 + (33 / 4) * t := by
  have hb := isProbDist_rayBelief ht0 (by linarith)
  rw [substituteForce_eq_voi exampleReward exampleChannelI hb, valueOfInfo_def, ← postValue_def,
    postValue_exampleChannelI hb.nonneg, optimalValue_exampleReward, rayBelief_apply_zero,
    rayBelief_apply_one, rayBelief_apply_two]
  have h0_12 : 3 * (1 / 6 : ℝ) + 3 / 4 * (7 / 12 - t) ≤
      9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 9 / 4 * (7 / 12 - t) := by linarith
  have h0_02 : 9 / 4 * (1 / 4 + t) + 3 / 4 * (1 / 6) + 9 / 4 * (7 / 12 - t) ≤
      9 * (1 / 4 + t) + 3 / 4 * (7 / 12 - t) := by linarith
  have h1_12 : 9 * (1 / 6 : ℝ) + 9 / 4 * (7 / 12 - t) ≤
      3 / 4 * (1 / 4 + t) + 9 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) := by linarith
  have h1_02 : 3 * (1 / 4 + t) + 9 / 4 * (7 / 12 - t) ≤
      3 / 4 * (1 / 4 + t) + 9 / 4 * (1 / 6) + 27 / 4 * (7 / 12 - t) := by linarith
  have hp_12 : 12 * (1 / 6 : ℝ) + 3 * (7 / 12 - t) ≤
      3 * (1 / 4 + t) + 3 * (1 / 6) + 9 * (7 / 12 - t) := by linarith
  have hp_02 : 12 * (1 / 4 + t) + 3 * (7 / 12 - t) ≤
      3 * (1 / 4 + t) + 3 * (1 / 6) + 9 * (7 / 12 - t) := by linarith
  rw [max_eq_right h0_12, max_eq_left h0_02, max_eq_right h1_12, max_eq_right h1_02,
    max_eq_right hp_12, max_eq_right hp_02]
  ring

/-- On the initial segment $t \in [0, 17/180]$, the second-order interaction along `rayBelief`
equals $5/64 + (3/16)t$. -/
theorem deltaVoI_rayBelief_eq_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 180) :
    deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief t) =
      5 / 64 + (3 / 16) * t := by
  have hb := isProbDist_rayBelief ht0 (by linarith)
  rw [bregman_decomposition exampleReward exampleChannelI exampleChannelJ hb,
    complementForce_rayBelief_eq_of_le ht0 ht1, substituteForce_rayBelief_eq ht0 (by linarith)]
  ring

/-- On $t \in [17/180, 7/60]$, the second-order interaction along `rayBelief` equals
$73/64 - (177/16)t$. -/
theorem deltaVoI_rayBelief_eq {t : ℝ} (ht0 : 17 / 180 ≤ t) (ht1 : t ≤ 7 / 60) :
    deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief t) =
      73 / 64 - (177 / 16) * t := by
  have hb := isProbDist_rayBelief (by linarith) (by linarith)
  rw [bregman_decomposition exampleReward exampleChannelI exampleChannelJ hb,
    complementForce_rayBelief_eq ht0 ht1, substituteForce_rayBelief_eq (by linarith) ht1]
  ring

/-- At the interaction boundary $t = 73/708$, the complement and substitute forces balance and
$\Delta\mathrm{VoI}$ vanishes. -/
theorem deltaVoI_rayBelief_interactionBoundary :
    deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief (73 / 708)) = 0 := by
  rw [deltaVoI_rayBelief_eq (by norm_num) (by norm_num)]
  norm_num

/-- Before the interaction boundary ($0 \le t < 73/708$), channels $i$ and $j$ are strict
complements along `rayBelief`. -/
theorem deltaVoI_rayBelief_pos_of_nonneg_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 73 / 708) :
    0 < deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief t) := by
  rcases le_or_gt t (17 / 180) with hle | hgt
  · rw [deltaVoI_rayBelief_eq_of_le ht0 hle]
    linarith
  · rw [deltaVoI_rayBelief_eq hgt.le (by linarith)]
    linarith

/-- On $t \in [3/32, 73/708)$, channels $i$ and $j$ are strict complements along `rayBelief`. -/
theorem deltaVoI_rayBelief_pos_of_lt {t : ℝ} (ht0 : 3 / 32 ≤ t) (ht1 : t < 73 / 708) :
    0 < deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief t) :=
  deltaVoI_rayBelief_pos_of_nonneg_lt (by linarith) ht1

/-- Strictly between the interaction boundary and the decision boundary ($73/708 < t \le 7/60$),
channels $i$ and $j$ become strict substitutes while still inside $\mathcal{D}_2$. -/
theorem deltaVoI_rayBelief_neg_of_gt {t : ℝ} (ht0 : 73 / 708 < t) (ht1 : t ≤ 7 / 60) :
    deltaVoI exampleReward exampleChannelI exampleChannelJ (rayBelief t) < 0 := by
  rw [deltaVoI_rayBelief_eq (by linarith) ht1]
  linarith

/-- The interaction boundary $t = 73/708$ strictly precedes the decision boundary $t = 7/60$. -/
theorem interactionBoundary_lt_decisionBoundary : (73 / 708 : ℝ) < 7 / 60 := by
  norm_num

end Papers.arxiv_2604_01443
