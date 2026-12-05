module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 12", arXiv:2606.21571 (v1), https://arxiv.org/abs/2606.21571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_21571.Preliminaries
public import PaperLib.Topology.FixedPoint.PropertyEA
public import PaperLib.Topology.MetricSpace.GMetricSpace.MustafaSimsConvergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Critique of Singh et al.'s Fixed-Point Assertions and Examples

Formalization of Section 5 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital
Topology, 12*, arXiv:2606.21571v1 (`main-06-19-26.tex`,
lines 769–906, together with figures `SinghEtal4.1.png`, `SinghEtalCors4-1-4-2.png`, and
`SinghEtal4.2.png`), reusing canonical `Combinatorics.Grid.cuAdjGraph`,
`SimpleGraph.IsDigitalContinuous`, `Function.IsCommonFixedPt`, `IsMetricWeaklyCommuting`,
`euclideanMetricSpace`, and `Int.dist_eq`.

## Main declarations

- **Subsection 5.1 — Discontinuous Euclidean digital contraction (`[EgeKaraca-Ban]` / `[BxSt19]`)**:
  - `Papers.«arxiv-2606.21571».discontContractionX0`,
    `Papers.«arxiv-2606.21571».discontContractionX1`,
    `Papers.«arxiv-2606.21571».discontContractionX2`,
    `Papers.«arxiv-2606.21571».discontContractionSet`,
    `Papers.«arxiv-2606.21571».discontPt0`, `Papers.«arxiv-2606.21571».discontPt1`,
    `Papers.«arxiv-2606.21571».discontPt2`,
    `Papers.«arxiv-2606.21571».discontContractionMap`,
    `Papers.«arxiv-2606.21571».isDigitalContraction_discontContractionMap`,
    `Papers.«arxiv-2606.21571».not_isDigitallyContinuousMap_discontContractionMap`.
- **Subsections 5.2–5.3 — "Theorem" 4.1 and "Corollaries" 4.1–4.2 (`SinghEtal4.1.png`,
  `SinghEtalCors4-1-4-2.png`)**:
  - `Papers.«arxiv-2606.21571».dist_le_self_of_isFixedPt_comp`,
    `Papers.«arxiv-2606.21571».commonFixedPt_four_pairwise_dist_zero`,
    `Papers.«arxiv-2606.21571».IsSinghAltSeq`,
    `Papers.«arxiv-2606.21571».SinghTheorem41`,
    `Papers.«arxiv-2606.21571».SinghCorollary41`,
    `Papers.«arxiv-2606.21571».singhCorollary41_denom_zero`,
    `Papers.«arxiv-2606.21571».SinghCorollary42`,
    `Papers.«arxiv-2606.21571».singhCorollary42_denom_zero_of_isFixedPt`.
  - Equilateral triangle refutation in `ℤ³`: `Papers.«arxiv-2606.21571».singhCycleSet`,
    `Papers.«arxiv-2606.21571».singhCycleShift`,
    `Papers.«arxiv-2606.21571».connected_cuAdj_singhCycleSet`,
    `Papers.«arxiv-2606.21571».completeSpace_euclidean_singhCycleSet`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_singhCycleShift`,
    `Papers.«arxiv-2606.21571».singhCycleShift_dist_eq_sqrt_two`,
    `Papers.«arxiv-2606.21571».singhCycleShift_denom_pos`,
    `Papers.«arxiv-2606.21571».singhCycleShift_ineq`,
    `Papers.«arxiv-2606.21571».isSinghAltSeq_singhCycleShift`,
    `Papers.«arxiv-2606.21571».tendsto_singhCycleShift_subseq`,
    `Papers.«arxiv-2606.21571».not_exists_isFixedPt_singhCycleShift`,
    `Papers.«arxiv-2606.21571».not_singhTheorem41`,
    `Papers.«arxiv-2606.21571».not_singhCorollary42`.
- **Subsections 5.4–5.7 — Examples 1–3 and "Theorem" 4.2 (`SinghEtal4.2.png`)**:
  - `Papers.«arxiv-2606.21571».singhExample1Set`,
    `Papers.«arxiv-2606.21571».dist_five_two_ne_one`,
    `Papers.«arxiv-2606.21571».dist_five_four_eq_one`,
    `Papers.«arxiv-2606.21571».zero_notMem_singhExample1Set`,
    `Papers.«arxiv-2606.21571».two_notMem_singhExample1Set`.
  - `Papers.«arxiv-2606.21571».singhExample2Set`, `Papers.«arxiv-2606.21571».singhR`,
    `Papers.«arxiv-2606.21571».singhU`, `Papers.«arxiv-2606.21571».singhS`,
    `Papers.«arxiv-2606.21571».singhT`, `Papers.«arxiv-2606.21571».singhR_zero_notMem`,
    `Papers.«arxiv-2606.21571».not_mapsTo_singhR`,
    `Papers.«arxiv-2606.21571».disjoint_image_singhU_Icc_five_nine`,
    `Papers.«arxiv-2606.21571».not_mapsTo_singhU`,
    `Papers.«arxiv-2606.21571».singhS_nine_notMem`,
    `Papers.«arxiv-2606.21571».not_mapsTo_singhS`, `Papers.«arxiv-2606.21571».mapsTo_singhT`.
  - `Papers.«arxiv-2606.21571».exists_commonFixedPt_comp_not_commonFixedPt`,
    `Papers.«arxiv-2606.21571».SinghTheorem42`, `Papers.«arxiv-2606.21571».singhThm42Set`,
    `Papers.«arxiv-2606.21571».singhThm42Flip`,
    `Papers.«arxiv-2606.21571».connected_cuAdj_singhThm42Set`,
    `Papers.«arxiv-2606.21571».completeSpace_euclidean_singhThm42Set`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_singhThm42Flip`,
    `Papers.«arxiv-2606.21571».surjective_singhThm42Flip`,
    `Papers.«arxiv-2606.21571».singhThm42Flip_comp_self`,
    `Papers.«arxiv-2606.21571».singhThm42Flip_expansion`,
    `Papers.«arxiv-2606.21571».not_exists_isFixedPt_singhThm42Flip`,
    `Papers.«arxiv-2606.21571».not_singhTheorem42`.
  - `Papers.«arxiv-2606.21571».singhExample3Set`, `Papers.«arxiv-2606.21571».singhConstOne`,
    `Papers.«arxiv-2606.21571».not_mapsTo_singhConstOne`,
    `Papers.«arxiv-2606.21571».existsUnique_commonFixedPt_singhConstOne`,
    `Papers.«arxiv-2606.21571».not_isFixedPt_singhConstOne_three`.

## Source correspondence

- Subsection 5.1 (lines 770–780, dubious assertions cited by `[SinghEtal]`):
  `discontContractionSet`, `discontContractionMap`, `isDigitalContraction_discontContractionMap`,
  `not_isDigitallyContinuousMap_discontContractionMap`.
- Subsections 5.2–5.3 (lines 782–850, `SinghEtal4.1.png`, `SinghEtalCors4-1-4-2.png`,
  `\label{fig:SinghEtal4.1}`, `\label{fig:SinghEtalCors4-1-4-2}`):
  `dist_le_self_of_isFixedPt_comp`, `commonFixedPt_four_pairwise_dist_zero`, `IsSinghAltSeq`,
  `SinghTheorem41`, `SinghCorollary41`, `singhCorollary41_denom_zero`, `SinghCorollary42`,
  `singhCorollary42_denom_zero_of_isFixedPt`, `singhCycleSet`, `singhCycleShift`,
  `not_singhTheorem41`, `not_singhCorollary42`.
- Subsection 5.4 (lines 851–861, Example 1 of `[SinghEtal]`): `singhExample1Set`,
  `dist_five_two_ne_one`, `dist_five_four_eq_one`, `zero_notMem_singhExample1Set`,
  `two_notMem_singhExample1Set`.
- Subsection 5.5 (lines 863–872, Example 2 of `[SinghEtal]`): `singhExample2Set`, `singhR`,
  `singhU`, `singhS`, `singhT`, `singhR_zero_notMem`, `not_mapsTo_singhR`,
  `disjoint_image_singhU_Icc_five_nine`, `not_mapsTo_singhU`, `singhS_nine_notMem`,
  `not_mapsTo_singhS`, `mapsTo_singhT`.
- Subsection 5.6 (lines 874–890, `SinghEtal4.2.png`, `\label{fig:SinghEtal4.2}`, "Theorem" 4.2
  of `[SinghEtal]`): `exists_commonFixedPt_comp_not_commonFixedPt`, `SinghTheorem42`,
  `singhThm42Set`, `singhThm42Flip`, `not_singhTheorem42`.
- Subsection 5.7 (lines 892–906, Example 3 of `[SinghEtal]`): `singhExample3Set`,
  `singhConstOne`, `not_mapsTo_singhConstOne`, `existsUnique_commonFixedPt_singhConstOne`,
  `not_isFixedPt_singhConstOne_three`.
-/

public section

namespace Papers.arxiv_2606_21571

open Finset

/-! ### 1. Discontinuous Euclidean Digital Contraction (`[BxSt19]` Example 4.1) -/

section DiscontinuousContraction

/-- First point `(0, 0, 0, 0, 0)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def discontContractionX0 : Fin 5 → ℤ := ![0, 0, 0, 0, 0]

/-- Definitional unfolding of `discontContractionX0`. -/
theorem discontContractionX0_def : discontContractionX0 = ![0, 0, 0, 0, 0] := rfl

/-- Second point `(2, 0, 0, 0, 0)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def discontContractionX1 : Fin 5 → ℤ := ![2, 0, 0, 0, 0]

/-- Definitional unfolding of `discontContractionX1`. -/
theorem discontContractionX1_def : discontContractionX1 = ![2, 0, 0, 0, 0] := rfl

/-- Third point `(1, 1, 1, 1, 1)` of the three-point counterexample in `ℤ^5`. -/
@[expose] def discontContractionX2 : Fin 5 → ℤ := ![1, 1, 1, 1, 1]

/-- Definitional unfolding of `discontContractionX2`. -/
theorem discontContractionX2_def : discontContractionX2 = ![1, 1, 1, 1, 1] := rfl

/-- Three-point `c_5`-connected digital image `{x_0, x_1, x_2} ⊆ ℤ^5` carrying a discontinuous
Euclidean contraction. -/
@[expose] def discontContractionSet : Set (Fin 5 → ℤ) :=
  {discontContractionX0, discontContractionX1, discontContractionX2}

/-- Definitional unfolding of `discontContractionSet`. -/
theorem discontContractionSet_def :
    discontContractionSet = {discontContractionX0, discontContractionX1, discontContractionX2} :=
  rfl

/-- Subtype point `x_0` in `discontContractionSet`. -/
@[expose] def discontPt0 : discontContractionSet := ⟨discontContractionX0, Or.inl rfl⟩

/-- Definitional unfolding of `discontPt0`. -/
theorem discontPt0_def : discontPt0 = ⟨discontContractionX0, Or.inl rfl⟩ := rfl

/-- Subtype point `x_1` in `discontContractionSet`. -/
@[expose] def discontPt1 : discontContractionSet := ⟨discontContractionX1, Or.inr (Or.inl rfl)⟩

/-- Definitional unfolding of `discontPt1`. -/
theorem discontPt1_def : discontPt1 = ⟨discontContractionX1, Or.inr (Or.inl rfl)⟩ := rfl

/-- Subtype point `x_2` in `discontContractionSet`. -/
@[expose] def discontPt2 : discontContractionSet := ⟨discontContractionX2, Or.inr (Or.inr rfl)⟩

/-- Definitional unfolding of `discontPt2`. -/
theorem discontPt2_def : discontPt2 = ⟨discontContractionX2, Or.inr (Or.inr rfl)⟩ := rfl

/-- Self-map sending `x_0 ↦ x_0`, `x_1 ↦ x_0`, and `x_2 ↦ x_1` on `discontContractionSet`. -/
@[expose] def discontContractionMap (x : discontContractionSet) : discontContractionSet :=
  if x.1 = discontContractionX2 then discontPt1 else discontPt0

/-- Definitional unfolding of `discontContractionMap`. -/
theorem discontContractionMap_def (x : discontContractionSet) :
    discontContractionMap x = if x.1 = discontContractionX2 then discontPt1 else discontPt0 := rfl

private lemma dist_discont_self (a : discontContractionSet) :
    @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist a a = 0 :=
  @dist_self _ (euclideanMetricSpace discontContractionSet).toPseudoMetricSpace a

private lemma dist_discont_comm (a b : discontContractionSet) :
    @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist a b =
      @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist b a :=
  @dist_comm _ (euclideanMetricSpace discontContractionSet).toPseudoMetricSpace a b

private lemma dist_discont_01 :
    @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist discontPt0 discontPt1 = 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_five]
  simp only [discontPt0, discontPt1, discontContractionX0, discontContractionX1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  rw [show ((0 : ℤ) : ℝ) - (2 : ℤ) = -2 by norm_num]
  simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dist_discont_02 :
    @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist discontPt0 discontPt2 =
      Real.sqrt 5 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_five]
  simp only [discontPt0, discontPt2, discontContractionX0, discontContractionX2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  norm_num

private lemma dist_discont_12 :
    @Dist.dist _ (euclideanMetricSpace discontContractionSet).toDist discontPt1 discontPt2 =
      Real.sqrt 5 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_five]
  simp only [discontPt1, discontPt2, discontContractionX1, discontContractionX2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  norm_num

private lemma discontPt_cases (a : discontContractionSet) :
    a = discontPt0 ∨ a = discontPt1 ∨ a = discontPt2 := by
  rcases a with ⟨_, rfl | rfl | rfl⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

/-- `discontContractionMap` is a Euclidean digital contraction with constant `2 / √5 < 1`. -/
theorem isDigitalContraction_discontContractionMap :
    @IsDigitalContraction discontContractionSet
      (euclideanMetricSpace discontContractionSet).toPseudoMetricSpace discontContractionMap := by
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨2 / Real.sqrt 5, div_pos (by norm_num) hsqrt5_pos,
    (div_lt_one hsqrt5_pos).mpr hsqrt5_gt2, fun x y ↦ ?_⟩
  have h00 : discontContractionMap discontPt0 = discontPt0 := by decide
  have h01 : discontContractionMap discontPt1 = discontPt0 := by decide
  have h02 : discontContractionMap discontPt2 = discontPt1 := by decide
  have hmul5 : 2 / Real.sqrt 5 * Real.sqrt 5 = 2 := div_mul_cancel₀ 2 hsqrt5_pos.ne'
  rcases discontPt_cases x with rfl | rfl | rfl <;>
    rcases discontPt_cases y with rfl | rfl | rfl
  · rw [h00, dist_discont_self]; exact mul_nonneg (by positivity) le_rfl
  · rw [h00, h01, dist_discont_self, dist_discont_01]; positivity
  · rw [h00, h02, dist_discont_01, dist_discont_02, hmul5]
  · rw [h01, h00, dist_discont_self, dist_discont_comm, dist_discont_01]
    exact mul_nonneg (by positivity) (by norm_num)
  · rw [h01, dist_discont_self, dist_discont_self]; exact mul_nonneg (by positivity) le_rfl
  · rw [h01, h02, dist_discont_01, dist_discont_12, hmul5]
  · rw [h02, h00, dist_discont_comm, dist_discont_01, dist_discont_comm discontPt2 discontPt0,
      dist_discont_02, hmul5]
  · rw [h02, h01, dist_discont_comm, dist_discont_01, dist_discont_comm discontPt2 discontPt1,
      dist_discont_12, hmul5]
  · rw [h02, dist_discont_self, dist_discont_self]; exact mul_nonneg (by positivity) le_rfl

/-- `discontContractionMap` is NOT `c_5`-continuous on `discontContractionSet` (`[BxSt19]`
Example 4.1, cited in Subsection 5.1). -/
theorem not_isDigitallyContinuousMap_discontContractionMap :
    ¬ ((Combinatorics.Grid.cuAdjGraph 5 5).induce discontContractionSet).IsDigitalContinuous
        ((Combinatorics.Grid.cuAdjGraph 5 5).induce discontContractionSet)
        discontContractionMap := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  push Not
  have h0 : discontContractionMap discontPt0 = discontPt0 := by decide
  have h2 : discontContractionMap discontPt2 = discontPt1 := by decide
  refine ⟨discontPt0, discontPt2, ?_, ?_⟩
  · rw [cuAdj_n_adj_iff]
    exact ⟨by decide, fun j ↦ by fin_cases j <;> decide⟩
  · rw [h0, h2, SimpleGraph.adjOrEq_iff, cuAdj_n_adj_iff]
    rintro (⟨_, hle⟩ | heq)
    · exact absurd (hle 0) (by decide)
    · exact absurd heq (by decide)

end DiscontinuousContraction

/-! ### 2. Subsections 5.2–5.3: "Theorem" 4.1, "Corollaries" 4.1–4.2, and 3-Cycle Refutation -/

section Theorem41Critique

/-- Subsection 5.2 (lines 812–818): if `a` is a fixed point of `R ∘ T`, then `dist a (R (T a)) = 0`
and the inequality `dist a (R (T a)) ≤ dist a (R (T a))` holds trivially without contradiction. -/
theorem dist_le_self_of_isFixedPt_comp {X : Type*} [PseudoMetricSpace X] {R T : X → X} {a : X}
    (hfix : Function.IsFixedPt (R ∘ T) a) :
    dist a (R (T a)) = 0 ∧ dist a (R (T a)) ≤ dist a (R (T a)) := by
  have hrt : R (T a) = a := hfix
  exact ⟨by rw [hrt, dist_self], le_rfl⟩

/-- Subsection 5.2 (lines 800–806): at a common fixed point `a` of `R, U, T, S`, the `(4.1)`
denominator `dist a (U (S a)) + dist a (R (T a))` and all pairwise distances vanish. -/
theorem commonFixedPt_four_pairwise_dist_zero {X : Type*} [PseudoMetricSpace X]
    {R U T S : X → X} {a : X}
    (hR : Function.IsFixedPt R a) (hU : Function.IsFixedPt U a)
    (hT : Function.IsFixedPt T a) (hS : Function.IsFixedPt S a) :
    dist a (U (S a)) + dist a (R (T a)) = 0 ∧
      dist a (U (S a)) = 0 ∧ dist a (R (T a)) = 0 ∧
      dist (R a) (S a) = 0 ∧ dist (T a) (U a) = 0 ∧
      dist a (R a) = 0 ∧ dist a (T a) = 0 := by
  have hr : R a = a := hR
  have hu : U a = a := hU
  have ht : T a = a := hT
  have hs : S a = a := hS
  simp [hr, hu, ht, hs]

/-- Alternating sequence `x_{2n+1} = T x_{2n}` and `x_{2n+2} = S x_{2n+1}` in `SinghEtal4.1.png`
and `SinghEtalCors4-1-4-2.png`. -/
@[expose] def IsSinghAltSeq {X : Type*} (T S : X → X) (x : ℕ → X) : Prop :=
  ∀ n : ℕ, x (2 * n + 1) = T (x (2 * n)) ∧ x (2 * n + 2) = S (x (2 * n + 1))

/-- Definitional unfolding of `IsSinghAltSeq`. -/
theorem isSinghAltSeq_def {X : Type*} (T S : X → X) (x : ℕ → X) :
    IsSinghAltSeq T S x =
      (∀ n : ℕ, x (2 * n + 1) = T (x (2 * n)) ∧ x (2 * n + 2) = S (x (2 * n + 1))) := rfl

/-- Characterization of `IsSinghAltSeq`. -/
@[simp, grind =] theorem isSinghAltSeq_iff {X : Type*} {T S : X → X} {x : ℕ → X} :
    IsSinghAltSeq T S x ↔
      ∀ n : ℕ, x (2 * n + 1) = T (x (2 * n)) ∧ x (2 * n + 2) = S (x (2 * n + 1)) := Iff.rfl

/-- Sessa's metric weak commutativity: `dist (f (g x)) (g (f x)) ≤ dist (f x) (g x)` for all
`x`. -/
@[expose] def IsMetricWeaklyCommuting {X : Type*} [PseudoMetricSpace X] (f g : X → X) : Prop :=
  ∀ x : X, dist (f (g x)) (g (f x)) ≤ dist (f x) (g x)

theorem commute_isMetricWeaklyCommuting {X : Type*} [PseudoMetricSpace X] {f g : X → X}
    (h : Function.Commute f g) : IsMetricWeaklyCommuting f g := fun x ↦ by
  rw [h x, dist_self]
  exact dist_nonneg

/-- Verbatim statement of "Theorem" 4.1 of `[SinghEtal]` (`SinghEtal4.1.png`, with the undefined
condition 1 strengthened to `IsMetricWeaklyCommuting R U` and pairwise `Function.Commute`). -/
@[expose] def SinghTheorem41 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → @CompleteSpace X d.toUniformSpace →
    ∀ (R U T S : X → X),
      (κ.induce X).IsDigitalContinuous (κ.induce X) R →
      (κ.induce X).IsDigitalContinuous (κ.induce X) U →
      (κ.induce X).IsDigitalContinuous (κ.induce X) T →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      (@IsMetricWeaklyCommuting X d.toPseudoMetricSpace R U ∧
        Function.Commute R U ∧ Function.Commute R T ∧ Function.Commute R S ∧
        Function.Commute U T ∧ Function.Commute U S ∧ Function.Commute T S) →
      (∀ x y : X, @Dist.dist X d.toDist (R (T x)) (U (S y)) ≤
        (@Dist.dist X d.toDist x (R (T x)) * @Dist.dist X d.toDist x (U (S y)) +
          @Dist.dist X d.toDist y (U (S y)) * @Dist.dist X d.toDist y (R (T x))) /
          (@Dist.dist X d.toDist x (U (S y)) + @Dist.dist X d.toDist y (R (T x)))) →
      ∀ a : X,
        (∃ (x : ℕ → X) (φ : ℕ → ℕ),
          IsSinghAltSeq T S x ∧ StrictMono φ ∧
            @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
              (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
        Function.IsCommonFixedPt R U a ∧ Function.IsCommonFixedPt T S a ∧
          ∀ b : X, Function.IsCommonFixedPt R U b ∧ Function.IsCommonFixedPt T S b → b = a

/-- Definitional unfolding of `SinghTheorem41`. -/
theorem singhTheorem41_def : SinghTheorem41 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → @CompleteSpace X d.toUniformSpace →
      ∀ (R U T S : X → X),
        (κ.induce X).IsDigitalContinuous (κ.induce X) R →
        (κ.induce X).IsDigitalContinuous (κ.induce X) U →
        (κ.induce X).IsDigitalContinuous (κ.induce X) T →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        (@IsMetricWeaklyCommuting X d.toPseudoMetricSpace R U ∧
          Function.Commute R U ∧ Function.Commute R T ∧ Function.Commute R S ∧
          Function.Commute U T ∧ Function.Commute U S ∧ Function.Commute T S) →
        (∀ x y : X, @Dist.dist X d.toDist (R (T x)) (U (S y)) ≤
          (@Dist.dist X d.toDist x (R (T x)) * @Dist.dist X d.toDist x (U (S y)) +
            @Dist.dist X d.toDist y (U (S y)) * @Dist.dist X d.toDist y (R (T x))) /
            (@Dist.dist X d.toDist x (U (S y)) + @Dist.dist X d.toDist y (R (T x)))) →
        ∀ a : X,
          (∃ (x : ℕ → X) (φ : ℕ → ℕ),
            IsSinghAltSeq T S x ∧ StrictMono φ ∧
              @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
                (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
          Function.IsCommonFixedPt R U a ∧ Function.IsCommonFixedPt T S a ∧
            ∀ b : X, Function.IsCommonFixedPt R U b ∧ Function.IsCommonFixedPt T S b → b = a) :=
  rfl

/-- Specialization of `SinghTheorem41` to `R = U = T = S = id` ("Corollary" 4.1 in
`SinghEtalCors4-1-4-2.png`). -/
@[expose] def SinghCorollary41 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (_κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → @CompleteSpace X d.toUniformSpace →
    (∀ x y : X, @Dist.dist X d.toDist x y ≤
      (@Dist.dist X d.toDist x x * @Dist.dist X d.toDist x y +
        @Dist.dist X d.toDist y y * @Dist.dist X d.toDist y x) /
        (@Dist.dist X d.toDist x y + @Dist.dist X d.toDist y x)) →
    ∀ a : X,
      (∃ (x : ℕ → X) (φ : ℕ → ℕ),
        IsSinghAltSeq id id x ∧ StrictMono φ ∧
          @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
            (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
      Function.IsFixedPt (id : X → X) a ∧
        ∀ b : X, Function.IsFixedPt (id : X → X) b → b = a

/-- Definitional unfolding of `SinghCorollary41`. -/
theorem singhCorollary41_def : SinghCorollary41 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (_κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → @CompleteSpace X d.toUniformSpace →
      (∀ x y : X, @Dist.dist X d.toDist x y ≤
        (@Dist.dist X d.toDist x x * @Dist.dist X d.toDist x y +
          @Dist.dist X d.toDist y y * @Dist.dist X d.toDist y x) /
          (@Dist.dist X d.toDist x y + @Dist.dist X d.toDist y x)) →
      ∀ a : X,
        (∃ (x : ℕ → X) (φ : ℕ → ℕ),
          IsSinghAltSeq id id x ∧ StrictMono φ ∧
            @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
              (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
        Function.IsFixedPt (id : X → X) a ∧
          ∀ b : X, Function.IsFixedPt (id : X → X) b → b = a) := rfl

/-- Diagnostic for "Corollary" 4.1 (`SinghEtalCors4-1-4-2.png`): at `x = y = a`, the `(4.1)`
denominator vanishes, and for any `x ≠ y` the inequality yields `dist x y ≤ 0`, forcing `X` to be
a subsingleton. -/
theorem singhCorollary41_denom_zero {X : Type*} [MetricSpace X] :
    (∀ a : X, dist a a + dist a a = 0) ∧
    (∀ x y : X, (dist x x * dist x y + dist y y * dist y x) / (dist x y + dist y x) = 0) ∧
    ((∀ x y : X, dist x y ≤
      (dist x x * dist x y + dist y y * dist y x) / (dist x y + dist y x)) →
      ∀ x y : X, x = y) := by
  have hrhs : ∀ x y : X,
      (dist x x * dist x y + dist y y * dist y x) / (dist x y + dist y x) = 0 := by
    intro x y; simp
  refine ⟨fun a ↦ by simp, hrhs, fun hineq x y ↦ by_contra fun hne ↦ ?_⟩
  have hle := hineq x y
  rw [hrhs x y] at hle
  exact (dist_pos.mpr hne).not_ge hle

/-- Verbatim statement of "Corollary" 4.2 of `[SinghEtal]` (`SinghEtalCors4-1-4-2.png`). -/
@[expose] def SinghCorollary42 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → @CompleteSpace X d.toUniformSpace → ∀ T : X → X,
    (κ.induce X).IsDigitalContinuous (κ.induce X) T →
    (∀ x y : X, @Dist.dist X d.toDist (T x) (T y) ≤
      (@Dist.dist X d.toDist x (T x) * @Dist.dist X d.toDist x (T y) +
        @Dist.dist X d.toDist y (T y) * @Dist.dist X d.toDist y (T x)) /
        (@Dist.dist X d.toDist x (T y) + @Dist.dist X d.toDist y (T x))) →
    ∀ a : X,
      (∃ (x : ℕ → X) (φ : ℕ → ℕ),
        IsSinghAltSeq T T x ∧ StrictMono φ ∧
          @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
            (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
      Function.IsFixedPt T a ∧ ∀ b : X, Function.IsFixedPt T b → b = a

/-- Definitional unfolding of `SinghCorollary42`. -/
theorem singhCorollary42_def : SinghCorollary42 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → @CompleteSpace X d.toUniformSpace → ∀ T : X → X,
      (κ.induce X).IsDigitalContinuous (κ.induce X) T →
      (∀ x y : X, @Dist.dist X d.toDist (T x) (T y) ≤
        (@Dist.dist X d.toDist x (T x) * @Dist.dist X d.toDist x (T y) +
          @Dist.dist X d.toDist y (T y) * @Dist.dist X d.toDist y (T x)) /
          (@Dist.dist X d.toDist x (T y) + @Dist.dist X d.toDist y (T x))) →
      ∀ a : X,
        (∃ (x : ℕ → X) (φ : ℕ → ℕ),
          IsSinghAltSeq T T x ∧ StrictMono φ ∧
            @Filter.Tendsto ℕ X (x ∘ φ) Filter.atTop
              (@nhds X d.toUniformSpace.toTopologicalSpace a)) →
        Function.IsFixedPt T a ∧ ∀ b : X, Function.IsFixedPt T b → b = a) := rfl

/-- Subsection 5.3 (lines 844–850): at a fixed point `a` of `T`, the denominator of
"Corollary" 4.2 at `x = y = a` vanishes. -/
theorem singhCorollary42_denom_zero_of_isFixedPt {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {a : X} (ha : Function.IsFixedPt T a) :
    dist a (T a) + dist a (T a) = 0 := by
  have h : T a = a := ha
  simp [h]

/-- Three-point equilateral triangle `{(0, 0, 0), (1, 1, 0), (1, 0, 1)} ⊆ ℤ³` refuting
`SinghTheorem41` and `SinghCorollary42` with strictly positive denominators everywhere. -/
@[expose] def singhCycleSet : Set (Fin 3 → ℤ) := {![0, 0, 0], ![1, 1, 0], ![1, 0, 1]}

/-- Definitional unfolding of `singhCycleSet`. -/
theorem singhCycleSet_def : singhCycleSet = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1]} := rfl

/-- First vertex `(0, 0, 0)` of `singhCycleSet`. -/
@[expose] def singhCyclePt0 : singhCycleSet := ⟨![0, 0, 0], Or.inl rfl⟩

/-- Definitional unfolding of `singhCyclePt0`. -/
theorem singhCyclePt0_def : singhCyclePt0 = ⟨![0, 0, 0], Or.inl rfl⟩ := rfl

/-- Second vertex `(1, 1, 0)` of `singhCycleSet`. -/
@[expose] def singhCyclePt1 : singhCycleSet := ⟨![1, 1, 0], Or.inr (Or.inl rfl)⟩

/-- Definitional unfolding of `singhCyclePt1`. -/
theorem singhCyclePt1_def : singhCyclePt1 = ⟨![1, 1, 0], Or.inr (Or.inl rfl)⟩ := rfl

/-- Third vertex `(1, 0, 1)` of `singhCycleSet`. -/
@[expose] def singhCyclePt2 : singhCycleSet := ⟨![1, 0, 1], Or.inr (Or.inr rfl)⟩

/-- Definitional unfolding of `singhCyclePt2`. -/
theorem singhCyclePt2_def : singhCyclePt2 = ⟨![1, 0, 1], Or.inr (Or.inr rfl)⟩ := rfl

/-- 3-cycle `p₀ ↦ p₁ ↦ p₂ ↦ p₀` on `singhCycleSet`. -/
@[expose] def singhCycleShift (x : singhCycleSet) : singhCycleSet :=
  if x.1 = ![0, 0, 0] then singhCyclePt1
  else if x.1 = ![1, 1, 0] then singhCyclePt2
  else singhCyclePt0

/-- Definitional unfolding of `singhCycleShift`. -/
theorem singhCycleShift_def (x : singhCycleSet) :
    singhCycleShift x =
      (if x.1 = ![0, 0, 0] then singhCyclePt1
        else if x.1 = ![1, 1, 0] then singhCyclePt2
        else singhCyclePt0) := rfl

theorem singhCycleSet_nonempty : singhCycleSet.Nonempty := ⟨![0, 0, 0], Or.inl rfl⟩

private lemma singhCyclePt_cases (a : singhCycleSet) :
    a = singhCyclePt0 ∨ a = singhCyclePt1 ∨ a = singhCyclePt2 := by
  rcases a with ⟨_, rfl | rfl | rfl⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

private lemma adj_cuAdj3_of_ne {x y : singhCycleSet} (hne : x ≠ y) :
    (Combinatorics.Grid.cuAdjGraph 3 3).Adj x.1 y.1 := by
  rw [cuAdj_n_adj_iff]
  refine ⟨Subtype.val_injective.ne hne, fun j ↦ ?_⟩
  rcases singhCyclePt_cases x with rfl | rfl | rfl <;>
    rcases singhCyclePt_cases y with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hne
    | (dsimp only [singhCyclePt0, singhCyclePt1, singhCyclePt2]; fin_cases j <;> decide)

/-- `singhCycleSet` is `c_3`-connected in `ℤ³`. -/
theorem connected_cuAdj_singhCycleSet :
    ((Combinatorics.Grid.cuAdjGraph 3 3).induce singhCycleSet).Connected := by
  let _ : Nonempty singhCycleSet := singhCycleSet_nonempty.to_subtype
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (adj_cuAdj3_of_ne hne)

/-- `(singhCycleSet, euclideanMetricSpace singhCycleSet)` is a complete metric space. -/
theorem completeSpace_euclidean_singhCycleSet :
    @CompleteSpace singhCycleSet (euclideanMetricSpace singhCycleSet).toUniformSpace :=
  @completeSpace_of_isUniformlyDiscreteSpace singhCycleSet (euclideanMetricSpace singhCycleSet)
    (isUniformlyDiscreteSpace_euclideanMetricSpace singhCycleSet)

/-- `singhCycleShift` is `c_3`-continuous on `singhCycleSet`. -/
theorem isDigitalContinuous_singhCycleShift :
    ((Combinatorics.Grid.cuAdjGraph 3 3).induce singhCycleSet).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 3 3).induce singhCycleSet) singhCycleShift := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  intro x y _
  rcases eq_or_ne (singhCycleShift x) (singhCycleShift y) with heq | hne
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr (congrArg Subtype.val heq))
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl (adj_cuAdj3_of_ne hne))

private lemma dist_singhCycle_comm (a b : singhCycleSet) :
    @Dist.dist _ (euclideanMetricSpace singhCycleSet).toDist a b =
      @Dist.dist _ (euclideanMetricSpace singhCycleSet).toDist b a :=
  @dist_comm _ (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace a b

private lemma dist_singhCycle_01 :
    @Dist.dist _ (euclideanMetricSpace singhCycleSet).toDist singhCyclePt0 singhCyclePt1 =
      Real.sqrt 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_three]
  simp only [singhCyclePt0, singhCyclePt1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

private lemma dist_singhCycle_02 :
    @Dist.dist _ (euclideanMetricSpace singhCycleSet).toDist singhCyclePt0 singhCyclePt2 =
      Real.sqrt 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_three]
  simp only [singhCyclePt0, singhCyclePt2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

private lemma dist_singhCycle_12 :
    @Dist.dist _ (euclideanMetricSpace singhCycleSet).toDist singhCyclePt1 singhCyclePt2 =
      Real.sqrt 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_three]
  simp only [singhCyclePt1, singhCyclePt2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- Every pair of distinct points in `singhCycleSet` has Euclidean distance `√2`. -/
theorem singhCycleShift_dist_eq_sqrt_two {x y : singhCycleSet} (hne : x ≠ y) :
    @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist x y = Real.sqrt 2 := by
  rcases singhCyclePt_cases x with rfl | rfl | rfl <;>
    rcases singhCyclePt_cases y with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact dist_singhCycle_01
  · exact dist_singhCycle_02
  · rw [dist_singhCycle_comm]; exact dist_singhCycle_01
  · exact absurd rfl hne
  · exact dist_singhCycle_12
  · rw [dist_singhCycle_comm]; exact dist_singhCycle_02
  · rw [dist_singhCycle_comm]; exact dist_singhCycle_12
  · exact absurd rfl hne

private lemma singhCycleShift_ne_self (x : singhCycleSet) : singhCycleShift x ≠ x := by
  rcases singhCyclePt_cases x with rfl | rfl | rfl <;> decide

private lemma singhCycleShift_two_ne_self (x : singhCycleSet) :
    singhCycleShift (singhCycleShift x) ≠ x := by
  rcases singhCyclePt_cases x with rfl | rfl | rfl <;> decide

/-- The `(4.1)` denominator is strictly positive for every `x, y : singhCycleSet`. -/
theorem singhCycleShift_denom_pos (x y : singhCycleSet) :
    0 < @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
        x (singhCycleShift y) +
      @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
        y (singhCycleShift x) := by
  by_cases hxy : x = singhCycleShift y
  · have hyx : y ≠ singhCycleShift x := fun h ↦ by
      have h2 := congrArg singhCycleShift hxy
      exact singhCycleShift_two_ne_self y (h2.symm.trans h.symm)
    exact add_pos_of_nonneg_of_pos
      (@dist_nonneg _ (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace _ _)
      ((@dist_pos _ (euclideanMetricSpace singhCycleSet) _ _).mpr hyx)
  · exact add_pos_of_pos_of_nonneg
      ((@dist_pos _ (euclideanMetricSpace singhCycleSet) _ _).mpr hxy)
      (@dist_nonneg _ (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace _ _)

/-- Contraction inequality `(4.1)` holds everywhere on `singhCycleSet` for `singhCycleShift`. -/
theorem singhCycleShift_ineq (x y : singhCycleSet) :
    @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
        (singhCycleShift x) (singhCycleShift y) ≤
      (@Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
          x (singhCycleShift x) *
        @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
          x (singhCycleShift y) +
        @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
          y (singhCycleShift y) *
        @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
          y (singhCycleShift x)) /
        (@Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
            x (singhCycleShift y) +
          @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
            y (singhCycleShift x)) := by
  have hx : @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
      x (singhCycleShift x) = Real.sqrt 2 :=
    singhCycleShift_dist_eq_sqrt_two (singhCycleShift_ne_self x).symm
  have hy : @Dist.dist singhCycleSet (euclideanMetricSpace singhCycleSet).toDist
      y (singhCycleShift y) = Real.sqrt 2 :=
    singhCycleShift_dist_eq_sqrt_two (singhCycleShift_ne_self y).symm
  have hden := singhCycleShift_denom_pos x y
  rw [hx, hy, ← mul_add, mul_div_cancel_right₀ _ hden.ne']
  rcases eq_or_ne (singhCycleShift x) (singhCycleShift y) with heq | hne
  · rw [heq, @dist_self _ (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace]
    exact Real.sqrt_nonneg 2
  · rw [singhCycleShift_dist_eq_sqrt_two hne]

/-- The iterate sequence `n ↦ singhCycleShift^[n] singhCyclePt0` satisfies `IsSinghAltSeq`. -/
theorem isSinghAltSeq_singhCycleShift :
    IsSinghAltSeq singhCycleShift singhCycleShift (fun n ↦ singhCycleShift^[n] singhCyclePt0) :=
  fun n ↦ ⟨Function.iterate_succ_apply' _ (2 * n) _,
    Function.iterate_succ_apply' _ (2 * n + 1) _⟩

/-- The subsequence `k ↦ singhCycleShift^[3 * k] singhCyclePt0` is constant `singhCyclePt0`. -/
theorem tendsto_singhCycleShift_subseq :
    @Filter.Tendsto ℕ singhCycleSet
      ((fun n ↦ singhCycleShift^[n] singhCyclePt0) ∘ (fun k ↦ 3 * k)) Filter.atTop
      (@nhds singhCycleSet
        (euclideanMetricSpace singhCycleSet).toUniformSpace.toTopologicalSpace singhCyclePt0) := by
  have h3 : ∀ z : singhCycleSet, singhCycleShift^[3] z = z := fun z ↦ by
    rcases singhCyclePt_cases z with rfl | rfl | rfl <;> decide
  have hconst : ∀ k : ℕ, singhCycleShift^[3 * k] singhCyclePt0 = singhCyclePt0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply, h3, ih]
  change @Filter.Tendsto ℕ singhCycleSet (fun k ↦ singhCycleShift^[3 * k] singhCyclePt0)
    Filter.atTop _
  simp_rw [hconst]
  exact @tendsto_const_nhds singhCycleSet
    (euclideanMetricSpace singhCycleSet).toUniformSpace.toTopologicalSpace ℕ singhCyclePt0
    Filter.atTop

/-- `singhCycleShift` has no fixed point on `singhCycleSet`. -/
theorem not_exists_isFixedPt_singhCycleShift :
    ¬ ∃ x : singhCycleSet, Function.IsFixedPt singhCycleShift x := by
  rintro ⟨x, hx⟩
  exact singhCycleShift_ne_self x hx

/-- Refutation of "Theorem" 4.1 of `[SinghEtal]` (`SinghEtal4.1.png`), witnessed by
`singhCycleSet` in `ℤ³` with `R = U = id` and `T = S = singhCycleShift`. -/
theorem not_singhTheorem41 : ¬ SinghTheorem41 := by
  intro h
  have hid_cont : ((Combinatorics.Grid.cuAdjGraph 3 3).induce singhCycleSet).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 3 3).induce singhCycleSet) id :=
    SimpleGraph.isDigitalContinuous_id _
  have hcomm : @IsMetricWeaklyCommuting singhCycleSet
        (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace id id ∧
      Function.Commute (id : singhCycleSet → singhCycleSet) id ∧
      Function.Commute (id : singhCycleSet → singhCycleSet) singhCycleShift ∧
      Function.Commute (id : singhCycleSet → singhCycleSet) singhCycleShift ∧
      Function.Commute (id : singhCycleSet → singhCycleSet) singhCycleShift ∧
      Function.Commute (id : singhCycleSet → singhCycleSet) singhCycleShift ∧
      Function.Commute singhCycleShift singhCycleShift :=
    ⟨@commute_isMetricWeaklyCommuting _
        (euclideanMetricSpace singhCycleSet).toPseudoMetricSpace _ _ (Function.Commute.refl _),
      Function.Commute.refl _,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, Function.Commute.refl _⟩
  have hsub : ∃ (x : ℕ → singhCycleSet) (φ : ℕ → ℕ),
      IsSinghAltSeq singhCycleShift singhCycleShift x ∧ StrictMono φ ∧
      @Filter.Tendsto ℕ singhCycleSet (x ∘ φ) Filter.atTop
        (@nhds singhCycleSet
          (euclideanMetricSpace singhCycleSet).toUniformSpace.toTopologicalSpace
          singhCyclePt0) :=
    ⟨fun n ↦ singhCycleShift^[n] singhCyclePt0, fun k ↦ 3 * k, isSinghAltSeq_singhCycleShift,
      fun _ _ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt (by norm_num), tendsto_singhCycleShift_subseq⟩
  obtain ⟨_, hTS, -⟩ := h 3 singhCycleSet (Combinatorics.Grid.cuAdjGraph 3 3)
    (euclideanMetricSpace singhCycleSet) singhCycleSet_nonempty
    completeSpace_euclidean_singhCycleSet id id singhCycleShift singhCycleShift
    hid_cont hid_cont isDigitalContinuous_singhCycleShift isDigitalContinuous_singhCycleShift
    hcomm singhCycleShift_ineq singhCyclePt0 hsub
  exact not_exists_isFixedPt_singhCycleShift ⟨singhCyclePt0, hTS.left⟩

/-- Refutation of "Corollary" 4.2 of `[SinghEtal]` (`SinghEtalCors4-1-4-2.png`), witnessed by
`singhCycleSet` in `ℤ³` and `T = singhCycleShift`. -/
theorem not_singhCorollary42 : ¬ SinghCorollary42 := by
  intro h
  have hsub : ∃ (x : ℕ → singhCycleSet) (φ : ℕ → ℕ),
      IsSinghAltSeq singhCycleShift singhCycleShift x ∧ StrictMono φ ∧
      @Filter.Tendsto ℕ singhCycleSet (x ∘ φ) Filter.atTop
        (@nhds singhCycleSet
          (euclideanMetricSpace singhCycleSet).toUniformSpace.toTopologicalSpace
          singhCyclePt0) :=
    ⟨fun n ↦ singhCycleShift^[n] singhCyclePt0, fun k ↦ 3 * k, isSinghAltSeq_singhCycleShift,
      fun _ _ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt (by norm_num), tendsto_singhCycleShift_subseq⟩
  obtain ⟨hfix, -⟩ := h 3 singhCycleSet (Combinatorics.Grid.cuAdjGraph 3 3)
    (euclideanMetricSpace singhCycleSet) singhCycleSet_nonempty
    completeSpace_euclidean_singhCycleSet singhCycleShift isDigitalContinuous_singhCycleShift
    singhCycleShift_ineq singhCyclePt0 hsub
  exact not_exists_isFixedPt_singhCycleShift ⟨singhCyclePt0, hfix⟩

end Theorem41Critique

/-! ### 3. Subsections 5.4–5.7: Examples 1–3 and "Theorem" 4.2 of `[SinghEtal]` -/

section SinghExamples

/-- Set `X = {3, 4, 5} ⊆ ℤ` from Example 1 of `[SinghEtal]` (Subsection 5.4). -/
@[expose] def singhExample1Set : Set ℤ := {3, 4, 5}

/-- Definitional unfolding of `singhExample1Set`. -/
theorem singhExample1Set_def : singhExample1Set = {3, 4, 5} := rfl

/-- In Example 1 of `[SinghEtal]`, `d(5, 2) = 3 ≠ 1` (refuting the claim `d(5, 2) = 1`). -/
theorem dist_five_two_ne_one : dist (5 : ℤ) (2 : ℤ) ≠ 1 := by
  rw [Int.dist_eq]
  norm_num

/-- In Example 1 of `[SinghEtal]`, `d(5, 4) = 1`. -/
theorem dist_five_four_eq_one : dist (5 : ℤ) (4 : ℤ) = 1 := by
  rw [Int.dist_eq]
  norm_num

/-- `0 ∉ {3, 4, 5}` (Subsection 5.4, second bullet). -/
theorem zero_notMem_singhExample1Set : (0 : ℤ) ∉ singhExample1Set := by
  simp [singhExample1Set]

/-- `2 ∉ {3, 4, 5}` (Subsection 5.4). -/
theorem two_notMem_singhExample1Set : (2 : ℤ) ∉ singhExample1Set := by
  simp [singhExample1Set]

/-- Interval `X = [0, 9]_ℤ = {0, ..., 9}` from Example 2 of `[SinghEtal]` (Subsection 5.5). -/
@[expose] def singhExample2Set : Set ℤ := Set.Icc 0 9

/-- Definitional unfolding of `singhExample2Set`. -/
theorem singhExample2Set_def : singhExample2Set = Set.Icc 0 9 := rfl

/-- Map `R(x) = x - 1` in Example 2 of `[SinghEtal]`. -/
@[expose] def singhR (x : ℤ) : ℤ := x - 1

/-- Definitional unfolding of `singhR`. -/
theorem singhR_def (x : ℤ) : singhR x = x - 1 := rfl

/-- Map `U(x) = 2x` in Example 2 of `[SinghEtal]`. -/
@[expose] def singhU (x : ℤ) : ℤ := 2 * x

/-- Definitional unfolding of `singhU`. -/
theorem singhU_def (x : ℤ) : singhU x = 2 * x := rfl

/-- Map `S(x) = x + 1` in Example 2 of `[SinghEtal]`. -/
@[expose] def singhS (x : ℤ) : ℤ := x + 1

/-- Definitional unfolding of `singhS`. -/
theorem singhS_def (x : ℤ) : singhS x = x + 1 := rfl

/-- Map `T(x) = ⌊x / 2⌋` in Example 2 of `[SinghEtal]`. -/
@[expose] def singhT (x : ℤ) : ℤ := x / 2

/-- Definitional unfolding of `singhT`. -/
theorem singhT_def (x : ℤ) : singhT x = x / 2 := rfl

/-- `R(0) = -1 ∉ [0, 9]_ℤ` (Subsection 5.5). -/
theorem singhR_zero_notMem : singhR 0 ∉ singhExample2Set := by
  simp [singhR, singhExample2Set]

/-- `R` does not map `[0, 9]_ℤ` into `[0, 9]_ℤ`. -/
theorem not_mapsTo_singhR : ¬ Set.MapsTo singhR singhExample2Set singhExample2Set := fun h ↦
  singhR_zero_notMem (h (by simp [singhExample2Set]))

/-- `U([5, 9]_ℤ) ∩ [0, 9]_ℤ = ∅` (Subsection 5.5). -/
theorem disjoint_image_singhU_Icc_five_nine :
    Disjoint (singhU '' Set.Icc 5 9) singhExample2Set := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hmem
  simp only [Set.mem_Icc] at hx
  simp only [singhU, singhExample2Set, Set.mem_Icc] at hmem
  omega

/-- `U` does not map `[0, 9]_ℤ` into `[0, 9]_ℤ`. -/
theorem not_mapsTo_singhU : ¬ Set.MapsTo singhU singhExample2Set singhExample2Set := fun h ↦ by
  have h5 : (5 : ℤ) ∈ singhExample2Set := by simp [singhExample2Set]
  have hu5 : singhU 5 ∈ singhExample2Set := h h5
  simp only [singhU, singhExample2Set, Set.mem_Icc] at hu5
  omega

/-- `S(9) = 10 ∉ [0, 9]_ℤ` (Subsection 5.5). -/
theorem singhS_nine_notMem : singhS 9 ∉ singhExample2Set := by
  simp [singhS, singhExample2Set]

/-- `S` does not map `[0, 9]_ℤ` into `[0, 9]_ℤ`. -/
theorem not_mapsTo_singhS : ¬ Set.MapsTo singhS singhExample2Set singhExample2Set := fun h ↦
  singhS_nine_notMem (h (by simp [singhExample2Set]))

/-- `T(x) = ⌊x / 2⌋` does map `[0, 9]_ℤ` into `[0, 9]_ℤ`. -/
theorem mapsTo_singhT : Set.MapsTo singhT singhExample2Set singhExample2Set := by
  intro x hx
  simp only [singhT, singhExample2Set, Set.mem_Icc] at hx ⊢
  omega

/-- Subsection 5.6 ("Theorem" 4.2 of `[SinghEtal]`, lines 884–890): on a nontrivial domain, a
common fixed point `a` of `R ∘ T` and `U ∘ S` need not be a common fixed point of `R, U, T, S`. -/
theorem exists_commonFixedPt_comp_not_commonFixedPt :
    ∃ (R U T S : ℤ → ℤ) (a : ℤ),
      Function.IsFixedPt (R ∘ T) a ∧ Function.IsFixedPt (U ∘ S) a ∧
      ¬ (Function.IsFixedPt R a ∧ Function.IsFixedPt U a ∧
         Function.IsFixedPt T a ∧ Function.IsFixedPt S a) := by
  refine ⟨fun x ↦ 1 - x, fun x ↦ 1 - x, fun x ↦ 1 - x, fun x ↦ 1 - x, 0, ?_, ?_, ?_⟩
  · simp [Function.IsFixedPt]
  · simp [Function.IsFixedPt]
  · simp [Function.IsFixedPt]

/-- Verbatim statement of "Theorem" 4.2 of `[SinghEtal]` (`SinghEtal4.2.png`, strengthening the
vague commutativity phrasing to include `MetricWeaklyCommuting R U` and pairwise `Commute`). -/
@[expose] def SinghTheorem42 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → @CompleteSpace X d.toUniformSpace →
    ∀ (R U T S : X → X),
      (κ.induce X).IsDigitalContinuous (κ.induce X) R →
      (κ.induce X).IsDigitalContinuous (κ.induce X) U →
      (κ.induce X).IsDigitalContinuous (κ.induce X) T →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      Function.Surjective R → Function.Surjective U →
      Function.Surjective T → Function.Surjective S →
      (@IsMetricWeaklyCommuting X d.toPseudoMetricSpace R U ∧
        Function.Commute R U ∧ Function.Commute R T ∧ Function.Commute R S ∧
        Function.Commute U T ∧ Function.Commute U S ∧ Function.Commute T S) →
      (∃ α β : ℝ, 0 < α ∧ 1 / 2 ≤ β ∧ β ≤ 1 ∧ 1 < α + β ∧
        ∀ x y : X,
          α * @Dist.dist X d.toDist x y +
            β * (@Dist.dist X d.toDist x (R (T x)) + @Dist.dist X d.toDist y (U (S y))) ≤
            @Dist.dist X d.toDist (R (T x)) (U (S y))) →
      ∃ a : X, Function.IsCommonFixedPt R U a ∧ Function.IsCommonFixedPt T S a

/-- Definitional unfolding of `SinghTheorem42`. -/
theorem singhTheorem42_def : SinghTheorem42 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → @CompleteSpace X d.toUniformSpace →
      ∀ (R U T S : X → X),
        (κ.induce X).IsDigitalContinuous (κ.induce X) R →
        (κ.induce X).IsDigitalContinuous (κ.induce X) U →
        (κ.induce X).IsDigitalContinuous (κ.induce X) T →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        Function.Surjective R → Function.Surjective U →
        Function.Surjective T → Function.Surjective S →
        (@IsMetricWeaklyCommuting X d.toPseudoMetricSpace R U ∧
          Function.Commute R U ∧ Function.Commute R T ∧ Function.Commute R S ∧
          Function.Commute U T ∧ Function.Commute U S ∧ Function.Commute T S) →
        (∃ α β : ℝ, 0 < α ∧ 1 / 2 ≤ β ∧ β ≤ 1 ∧ 1 < α + β ∧
          ∀ x y : X,
            α * @Dist.dist X d.toDist x y +
              β * (@Dist.dist X d.toDist x (R (T x)) + @Dist.dist X d.toDist y (U (S y))) ≤
              @Dist.dist X d.toDist (R (T x)) (U (S y))) →
        ∃ a : X, Function.IsCommonFixedPt R U a ∧ Function.IsCommonFixedPt T S a) := rfl

/-- Two-point interval `{0, 1} ⊆ ℤ¹` refuting "Theorem" 4.2 of `[SinghEtal]`. -/
@[expose] def singhThm42Set : Set (Fin 1 → ℤ) := {![0], ![1]}

/-- Definitional unfolding of `singhThm42Set`. -/
theorem singhThm42Set_def : singhThm42Set = {![0], ![1]} := rfl

/-- Point `![0]` in `singhThm42Set`. -/
@[expose] def singhThm42Pt0 : singhThm42Set := ⟨![0], Or.inl rfl⟩

/-- Definitional unfolding of `singhThm42Pt0`. -/
theorem singhThm42Pt0_def : singhThm42Pt0 = ⟨![0], Or.inl rfl⟩ := rfl

/-- Point `![1]` in `singhThm42Set`. -/
@[expose] def singhThm42Pt1 : singhThm42Set := ⟨![1], Or.inr rfl⟩

/-- Definitional unfolding of `singhThm42Pt1`. -/
theorem singhThm42Pt1_def : singhThm42Pt1 = ⟨![1], Or.inr rfl⟩ := rfl

/-- Swap involution `![0] ↔ ![1]` on `singhThm42Set`. -/
@[expose] def singhThm42Flip (x : singhThm42Set) : singhThm42Set :=
  if x.1 = ![0] then singhThm42Pt1 else singhThm42Pt0

/-- Definitional unfolding of `singhThm42Flip`. -/
theorem singhThm42Flip_def (x : singhThm42Set) :
    singhThm42Flip x = if x.1 = ![0] then singhThm42Pt1 else singhThm42Pt0 := rfl

theorem singhThm42Set_nonempty : singhThm42Set.Nonempty := ⟨![0], Or.inl rfl⟩

private lemma singhThm42Pt_cases (a : singhThm42Set) :
    a = singhThm42Pt0 ∨ a = singhThm42Pt1 := by
  rcases a with ⟨_, rfl | rfl⟩
  exacts [.inl rfl, .inr rfl]

private lemma singhThm42_adj_01 : (Combinatorics.Grid.cuAdjGraph 1 1).Adj ![0] ![1] := by
  rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_one]
  decide

/-- `singhThm42Set` is `c_1`-connected in `ℤ¹`. -/
theorem connected_cuAdj_singhThm42Set :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce singhThm42Set).Connected := by
  let _ : Nonempty singhThm42Set := singhThm42Set_nonempty.to_subtype
  refine ⟨fun u v ↦ ?_⟩
  rcases singhThm42Pt_cases u with rfl | rfl <;> rcases singhThm42Pt_cases v with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable singhThm42_adj_01
  · exact SimpleGraph.Adj.reachable singhThm42_adj_01.symm
  · exact SimpleGraph.Reachable.refl _

/-- `(singhThm42Set, euclideanMetricSpace singhThm42Set)` is a complete metric space. -/
theorem completeSpace_euclidean_singhThm42Set :
    @CompleteSpace singhThm42Set (euclideanMetricSpace singhThm42Set).toUniformSpace :=
  @completeSpace_of_isUniformlyDiscreteSpace singhThm42Set (euclideanMetricSpace singhThm42Set)
    (isUniformlyDiscreteSpace_euclideanMetricSpace singhThm42Set)

/-- `singhThm42Flip` is `c_1`-continuous on `singhThm42Set`. -/
theorem isDigitalContinuous_singhThm42Flip :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce singhThm42Set).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce singhThm42Set) singhThm42Flip := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  intro x y _
  rcases singhThm42Pt_cases x with rfl | rfl <;> rcases singhThm42Pt_cases y with rfl | rfl
  · exact SimpleGraph.adjOrEq_refl _ _
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl singhThm42_adj_01.symm)
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl singhThm42_adj_01)
  · exact SimpleGraph.adjOrEq_refl _ _

private lemma singhThm42Flip_invol (x : singhThm42Set) :
    singhThm42Flip (singhThm42Flip x) = x := by
  rcases singhThm42Pt_cases x with rfl | rfl <;> decide

/-- `singhThm42Flip` is surjective on `singhThm42Set`. -/
theorem surjective_singhThm42Flip : Function.Surjective singhThm42Flip := fun y ↦
  ⟨singhThm42Flip y, singhThm42Flip_invol y⟩

/-- `singhThm42Flip ∘ singhThm42Flip = id`. -/
theorem singhThm42Flip_comp_self : singhThm42Flip ∘ singhThm42Flip = id :=
  funext singhThm42Flip_invol

/-- `singhThm42Flip` satisfies the expansion inequality of `SinghTheorem42` with `α = 1 / 2`,
`β = 1`. -/
theorem singhThm42Flip_expansion (x y : singhThm42Set) :
    (1 / 2 : ℝ) * @Dist.dist singhThm42Set (euclideanMetricSpace singhThm42Set).toDist x y +
      1 * (@Dist.dist singhThm42Set (euclideanMetricSpace singhThm42Set).toDist x
          (singhThm42Flip (singhThm42Flip x)) +
        @Dist.dist singhThm42Set (euclideanMetricSpace singhThm42Set).toDist y
          (singhThm42Flip (singhThm42Flip y))) ≤
      @Dist.dist singhThm42Set (euclideanMetricSpace singhThm42Set).toDist
        (singhThm42Flip (singhThm42Flip x)) (singhThm42Flip (singhThm42Flip y)) := by
  rw [singhThm42Flip_invol, singhThm42Flip_invol,
    @dist_self _ (euclideanMetricSpace singhThm42Set).toPseudoMetricSpace x,
    @dist_self _ (euclideanMetricSpace singhThm42Set).toPseudoMetricSpace y]
  linarith [@dist_nonneg _ (euclideanMetricSpace singhThm42Set).toPseudoMetricSpace x y]

/-- `singhThm42Flip` has no fixed point on `singhThm42Set`. -/
theorem not_exists_isFixedPt_singhThm42Flip :
    ¬ ∃ a : singhThm42Set, Function.IsFixedPt singhThm42Flip a := by
  rintro ⟨a, ha⟩
  rcases singhThm42Pt_cases a with rfl | rfl <;> revert ha <;> decide

/-- Refutation of "Theorem" 4.2 of `[SinghEtal]` (`SinghEtal4.2.png`), witnessed by
`singhThm42Set` and `R = U = T = S = singhThm42Flip` with `α = 1 / 2`, `β = 1`. -/
theorem not_singhTheorem42 : ¬ SinghTheorem42 := by
  intro h
  have hcomm : @IsMetricWeaklyCommuting singhThm42Set
        (euclideanMetricSpace singhThm42Set).toPseudoMetricSpace singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip ∧
      Function.Commute singhThm42Flip singhThm42Flip :=
    ⟨@commute_isMetricWeaklyCommuting _
        (euclideanMetricSpace singhThm42Set).toPseudoMetricSpace _ _ (Function.Commute.refl _),
      Function.Commute.refl _,
      Function.Commute.refl _, Function.Commute.refl _, Function.Commute.refl _,
      Function.Commute.refl _, Function.Commute.refl _⟩
  obtain ⟨a, ha, -⟩ := h 1 singhThm42Set (Combinatorics.Grid.cuAdjGraph 1 1)
    (euclideanMetricSpace singhThm42Set) singhThm42Set_nonempty
    completeSpace_euclidean_singhThm42Set singhThm42Flip singhThm42Flip singhThm42Flip
    singhThm42Flip isDigitalContinuous_singhThm42Flip isDigitalContinuous_singhThm42Flip
    isDigitalContinuous_singhThm42Flip isDigitalContinuous_singhThm42Flip
    surjective_singhThm42Flip surjective_singhThm42Flip surjective_singhThm42Flip
    surjective_singhThm42Flip hcomm
    ⟨1 / 2, 1, by norm_num, by norm_num, le_rfl, by norm_num, singhThm42Flip_expansion⟩
  exact not_exists_isFixedPt_singhThm42Flip ⟨a, ha.left⟩

/-- Set `X = {3, 4, 5} ⊆ ℤ` from Example 3 of `[SinghEtal]` (Subsection 5.7). -/
@[expose] def singhExample3Set : Set ℤ := {3, 4, 5}

/-- Definitional unfolding of `singhExample3Set`. -/
theorem singhExample3Set_def : singhExample3Set = {3, 4, 5} := rfl

/-- Constant function `x ↦ 1` on `ℤ` from Example 3 of `[SinghEtal]`. -/
@[expose] def singhConstOne (_ : ℤ) : ℤ := 1

/-- Definitional unfolding of `singhConstOne`. -/
theorem singhConstOne_def (x : ℤ) : singhConstOne x = 1 := rfl

/-- `singhConstOne` does not map `X = {3, 4, 5}` into `X` (Subsection 5.7, first bullet). -/
theorem not_mapsTo_singhConstOne :
    ¬ Set.MapsTo singhConstOne singhExample3Set singhExample3Set := by
  intro h
  have hmem : singhConstOne 3 ∈ singhExample3Set := h (by simp [singhExample3Set])
  simp [singhConstOne, singhExample3Set] at hmem

/-- On `ℤ`, `1` is the unique fixed point of `singhConstOne` (Subsection 5.7, second bullet). -/
theorem existsUnique_commonFixedPt_singhConstOne :
    ∃! x : ℤ, Function.IsFixedPt singhConstOne x :=
  ⟨1, rfl, fun _ hy ↦ hy.symm⟩

/-- `3` is not a fixed point of `singhConstOne` (Subsection 5.7, third bullet). -/
theorem not_isFixedPt_singhConstOne_three : ¬ Function.IsFixedPt singhConstOne 3 := by
  simp [Function.IsFixedPt, singhConstOne]

end SinghExamples

end Papers.arxiv_2606_21571
