module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic Extragradient Setup, Variational Inequality Gap, and Variance/Step Bounds

This module formalizes the foundational definitions, deterministic projection estimates, and
probabilistic oracle assumptions for Same-Sample and Independent-Sample Stochastic Extragradient
(`S-SEG` and `I-SEG`) on monotone variational inequality problems (`VIP`s) in real inner product
and Hilbert spaces:

1. **Minty variational inequality and restricted gap function**: `IsMintyVIPSol`, equivalence with
   Stampacchia variational inequalities for monotone continuous operators on convex sets
   (`isMintyVIPSol_iff_isVariationalInequalitySol`), closedness of the Minty solution set on closed
   domains (`isClosed_setOf_isMintyVIPSol`), `restrictedGap`, `ballGap`, finiteness on compact
   domains (`bddAbove_gapImage_of_isCompact`), Nesterov's interior characterization
   (`restrictedGap_eq_zero_iff_isMintyVIPSol`), discrete averaging inequalities
   (`restrictedGap_ergodicAvg_le`, `restrictedGap_weightedAvg_le`), and Jensen's inequality for
   Bochner expectations (`restrictedGap_integral_le_integral_restrictedGap`).
2. **Finite-sum stochastic VIP model, regularity, and SEG recursions**: `meanOperator`,
   `IsLipschitzOn`, `IsUniformLipschitzOn`, `IsQuasiStrictlyMonotoneOn`, `segIter`, `segExtrap`,
   `ergodicAvg`, `weightedAvg`, and convexity preservation.
3. **Stochastic oracle conditions and adaptedness**: `IsUnbiasedOracle`, `HasBoundedVariance`,
   `HasGeneralizedVarianceBound`, `stronglyAdapted_segIter`, `stronglyAdapted_segExtrap`, and
   variance bounds implied by uniform Lipschitzness (`norm_sample_sq_le_of_uniformLipschitzOn`,
   `uniformLipschitzOn_implies_generalizedVarianceBound`,
   `uniformLipschitzOn_implies_boundedVariance_of_compact`).
4. **One-step projection key bound and non-vacuity**: `seg_first_key_bound`,
   `segIter_first_key_bound`, and a joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Minty VIP and restricted gap**: `IsMintyVIPSol`, `isMintyVIPSol_def`, `isMintyVIPSol_iff`,
  `IsMintyVIPSol.mem`, `IsMintyVIPSol.inner_nonpos`,
  `isMintyVIPSol_iff_isVariationalInequalitySol`, `isClosed_setOf_isMintyVIPSol`,
  `restrictedGap`, `restrictedGap_def`, `bddAbove_gapImage_of_isCompact`, `restrictedGap_nonneg`,
  `restrictedGap_nonneg_of_isVariationalInequalitySol`, `inner_le_restrictedGap`,
  `restrictedGap_le_iff`, `restrictedGap_eq_zero_iff_isMintyVIPSol`,
  `restrictedGap_ergodicAvg_eq`, `restrictedGap_ergodicAvg_le_of_sum_le`,
  `restrictedGap_ergodicAvg_le`, `restrictedGap_weightedAvg_eq`,
  `restrictedGap_weightedAvg_le_of_sum_le`, `restrictedGap_weightedAvg_le`,
  `restrictedGap_integral_le_integral_restrictedGap`, `ballGap`, `ballGap_def`, `ballGap_nonneg`,
  `ballGap_eq_zero_iff_isMintyVIPSol`.
- **Finite-sum model and regularity**: `meanOperator`, `meanOperator_def`, `meanOperator_apply`,
  `IsLipschitzOn`, `isLipschitzOn_def`, `isLipschitzOn_iff`, `IsLipschitzOn.pos`,
  `IsLipschitzOn.norm_sub_le`, `IsLipschitzOn.continuousOn`, `IsUniformLipschitzOn`,
  `isUniformLipschitzOn_def`, `isUniformLipschitzOn_iff`, `IsUniformLipschitzOn.isLipschitzOn`,
  `IsUniformLipschitzOn.isLipschitzOn_meanOperator`, `IsQuasiStrictlyMonotoneOn`,
  `isQuasiStrictlyMonotoneOn_def`, `isQuasiStrictlyMonotoneOn_iff`.
- **SEG recursions and averages**: `segIter`, `segExtrap`, `segIter_def`, `segExtrap_def`,
  `segIter_zero`, `segIter_succ`, `segExtrap_eq`, `segIter_mem`, `segExtrap_mem`, `ergodicAvg`,
  `ergodicAvg_def`, `ergodicAvg_mem_convex`, `weightedAvg`, `weightedAvg_def`,
  `weightedAvg_mem_convex`.
- **Stochastic oracle, adaptedness, and variance bounds**: `IsUnbiasedOracle`,
  `isUnbiasedOracle_def`, `isUnbiasedOracle_iff`, `IsUnbiasedOracle.integrable_sample`,
  `IsUnbiasedOracle.integrable_mean`, `IsUnbiasedOracle.condExp_ae_eq`, `HasBoundedVariance`,
  `hasBoundedVariance_def`, `hasBoundedVariance_iff`, `HasBoundedVariance.nonneg`,
  `HasBoundedVariance.integrable_sq`, `HasBoundedVariance.condExp_le`,
  `HasGeneralizedVarianceBound`, `hasGeneralizedVarianceBound_def`,
  `hasGeneralizedVarianceBound_iff`, `HasGeneralizedVarianceBound.nonneg_A`,
  `HasGeneralizedVarianceBound.nonneg_sigma`, `HasGeneralizedVarianceBound.integrable_sq`,
  `HasGeneralizedVarianceBound.condExp_le`, `stronglyAdapted_segIter`,
  `stronglyAdapted_segExtrap`, `stronglyAdapted_segIter_of_continuousOn`,
  `stronglyAdapted_segExtrap_of_continuousOn`, `stronglyAdapted_segIter_of_adapted_succ`,
  `stronglyMeasurable_segExtrap_of_adapted_succ`, `norm_sample_sq_le_of_uniformLipschitzOn`,
  `uniformLipschitzOn_implies_generalizedVarianceBound`,
  `uniformLipschitzOn_implies_boundedVariance_of_compact`.
- **One-step projection bound and non-vacuity**: `seg_first_key_bound`,
  `segIter_first_key_bound`, `exists_joint_seg_witness`.

## Source correspondence

Anchored to `arxiv.tex`:

- `\label{eqn:VIP}`: `IsMintyVIPSol`, `isMintyVIPSol_iff_isVariationalInequalitySol`,
  `isClosed_setOf_isMintyVIPSol`.
- `\label{eqn:objective-F}`: `meanOperator`.
- `\label{eqn:I-SEG}`, `\label{eqn:S-SEG}`: `segIter`, `segExtrap`.
- `\label{eqn:gap-function}`: `restrictedGap`, `ballGap`, `restrictedGap_eq_zero_iff_isMintyVIPSol`,
  `restrictedGap_integral_le_integral_restrictedGap`.
- `\label{assumption:monotonicity}`,
  `\label{assumption:uniform-lipschitzness}`: `GameTheory.IsMonotoneOperatorOn`, `IsLipschitzOn`,
  `IsUniformLipschitzOn`, `IsUniformLipschitzOn.isLipschitzOn_meanOperator`.
- `\label{assumption:unbiasedness}`,
  `\label{assumption:generalized-variance-bound}`: `IsUnbiasedOracle`, `HasBoundedVariance`,
  `HasGeneralizedVarianceBound`.
- `\label{proposition:uniform-lipschitzness-implies-variance-bound}`:
  `norm_sample_sq_le_of_uniformLipschitzOn`,
  `uniformLipschitzOn_implies_generalizedVarianceBound`,
  `uniformLipschitzOn_implies_boundedVariance_of_compact`.
- `\label{assumption:quasi-strict-monotone}`: `IsQuasiStrictlyMonotoneOn`.
- `\label{lemma:first-key-bound}`: `seg_first_key_bound`, `segIter_first_key_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_06182

/-! ### Minty Variational Inequality and Restricted Gap Function -/

section DeterministicVIP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x : E` solves the Minty (weak) variational inequality on `X : Set E` for operator
`F : E → E` if `x ∈ X` and `inner ℝ (F u) (x - u) ≤ 0` for all `u ∈ X`. -/
def IsMintyVIPSol (X : Set E) (F : E → E) (x : E) : Prop :=
  x ∈ X ∧ ∀ u ∈ X, inner ℝ (F u) (x - u) ≤ 0

/-- Definitional equality for `Papers.arxiv_2608_06182.IsMintyVIPSol`. -/
lemma isMintyVIPSol_def (X : Set E) (F : E → E) (x : E) :
    IsMintyVIPSol X F x = (x ∈ X ∧ ∀ u ∈ X, inner ℝ (F u) (x - u) ≤ 0) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2608_06182.IsMintyVIPSol`. -/
@[simp, grind =]
lemma isMintyVIPSol_iff {X : Set E} {F : E → E} {x : E} :
    IsMintyVIPSol X F x ↔ x ∈ X ∧ ∀ u ∈ X, inner ℝ (F u) (x - u) ≤ 0 :=
  Iff.rfl

/-- Any Minty variational inequality solution belongs to the constraint set `X`. -/
lemma IsMintyVIPSol.mem {X : Set E} {F : E → E} {x : E} (h : IsMintyVIPSol X F x) : x ∈ X :=
  h.1

/-- Any Minty variational inequality solution `x` satisfies `inner ℝ (F u) (x - u) ≤ 0` for all
`u ∈ X`. -/
lemma IsMintyVIPSol.inner_nonpos {X : Set E} {F : E → E} {x u : E}
    (h : IsMintyVIPSol X F x) (hu : u ∈ X) : inner ℝ (F u) (x - u) ≤ 0 :=
  h.2 u hu

/-- Equivalence between Minty and Stampacchia variational inequality solutions for an operator `F`
that is monotone and continuous on a convex set `X`. -/
theorem isMintyVIPSol_iff_isVariationalInequalitySol {X : Set E} (hconv : Convex ℝ X)
    {F : E → E} (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X)
    {x : E} :
    IsMintyVIPSol X F x ↔ GameTheory.IsVariationalInequalitySol X F x := by
  rw [isMintyVIPSol_iff, GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have hneg : x - u = -(u - x) := by abel
  rw [hneg, inner_neg_right, neg_nonpos]

/-- On a closed constraint set `X`, the set of Minty variational inequality solutions is closed
for every operator `F : E → E`. -/
theorem isClosed_setOf_isMintyVIPSol {X : Set E} (hX : IsClosed X) (F : E → E) :
    IsClosed {x : E | IsMintyVIPSol X F x} := by
  have hset :
      {x : E | IsMintyVIPSol X F x} = X ∩ ⋂ u ∈ X, {x : E | inner ℝ (F u) (x - u) ≤ 0} := by
    ext x
    simp [isMintyVIPSol_iff]
  rw [hset]
  refine hX.inter (isClosed_biInter fun u _ ↦ ?_)
  exact isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

/-- The restricted gap function `sSup ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))` for a
variational inequality on `X` restricted to `Z`. -/
noncomputable def restrictedGap (X Z : Set E) (F : E → E) (x : E) : ℝ :=
  sSup ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))

/-- Definitional equality for `Papers.arxiv_2608_06182.restrictedGap`. -/
lemma restrictedGap_def (X Z : Set E) (F : E → E) (x : E) :
    restrictedGap X Z F x = sSup ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z)) :=
  rfl

/-- If `X ∩ Z` is compact and `F` is continuous on `X ∩ Z`, then the image defining
`restrictedGap X Z F x` is bounded above. -/
theorem bddAbove_gapImage_of_isCompact {X Z : Set E} {F : E → E}
    (hcomp : IsCompact (X ∩ Z)) (hcont : ContinuousOn F (X ∩ Z)) (x : E) :
    BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z)) :=
  (hcomp.image_of_continuousOn
    (hcont.inner (continuousOn_const.sub continuousOn_id))).bddAbove

/-- The restricted gap function is nonnegative at any point `x ∈ X ∩ Z` provided the defining
image set is bounded above. -/
theorem restrictedGap_nonneg {X Z : Set E} {F : E → E} {x : E} (hx : x ∈ X ∩ Z)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))) :
    0 ≤ restrictedGap X Z F x := by
  rw [restrictedGap_def]
  exact le_csSup hbdd ⟨x, hx, by simp⟩

/-- If `Z` contains a Stampacchia variational inequality solution `xStar` and `x ∈ X`, then
`0 ≤ restrictedGap X Z F x` provided the defining image set is bounded above. -/
theorem restrictedGap_nonneg_of_isVariationalInequalitySol {X Z : Set E} {F : E → E}
    {x xStar : E} (hx : x ∈ X) (hxStar : GameTheory.IsVariationalInequalitySol X F xStar)
    (hxStarZ : xStar ∈ Z)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))) :
    0 ≤ restrictedGap X Z F x := by
  rw [restrictedGap_def]
  exact le_trans (hxStar.inner_nonneg hx) (le_csSup hbdd ⟨xStar, ⟨hxStar.mem, hxStarZ⟩, rfl⟩)

/-- Every `u ∈ X ∩ Z` gives a lower bound `inner ℝ (F u) (x - u) ≤ restrictedGap X Z F x` when
the defining image set is bounded above. -/
theorem inner_le_restrictedGap {X Z : Set E} {F : E → E} {x u : E} (hu : u ∈ X ∩ Z)
    (hbdd : BddAbove ((fun v ↦ inner ℝ (F v) (x - v)) '' (X ∩ Z))) :
    inner ℝ (F u) (x - u) ≤ restrictedGap X Z F x := by
  rw [restrictedGap_def]
  exact le_csSup hbdd ⟨u, hu, rfl⟩

/-- Characterization of upper bounds `restrictedGap X Z F x ≤ c` when `X ∩ Z` is nonempty and
the defining image set is bounded above. -/
theorem restrictedGap_le_iff {X Z : Set E} {F : E → E} {x : E} {c : ℝ}
    (hne : (X ∩ Z).Nonempty)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))) :
    restrictedGap X Z F x ≤ c ↔ ∀ u ∈ X ∩ Z, inner ℝ (F u) (x - u) ≤ c := by
  rw [restrictedGap_def, csSup_le_iff hbdd (hne.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Nesterov's interior characterization of the restricted gap function: when `X` is convex, `F`
is monotone on `X`, `x ∈ X ∩ interior Z`, and the gap image at `x` is bounded above, we have
`restrictedGap X Z F x = 0` if and only if `x` is a Minty variational inequality solution. -/
theorem restrictedGap_eq_zero_iff_isMintyVIPSol {X Z : Set E} (hconv : Convex ℝ X)
    {F : E → E} (hmono : GameTheory.IsMonotoneOperatorOn X F) {x : E}
    (hxX : x ∈ X) (hxZ : x ∈ interior Z)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))) :
    restrictedGap X Z F x = 0 ↔ IsMintyVIPSol X F x := by
  refine ⟨fun hzero ↦ ⟨hxX, fun u hu ↦ ?_⟩, fun ⟨_, hminty⟩ ↦ ?_⟩
  · let g : ℝ → E := fun t ↦ (1 - t) • x + t • u
    have hg_cont : Continuous g := by fun_prop
    have hopen : IsOpen (g ⁻¹' interior Z) := isOpen_interior.preimage hg_cont
    have h0_mem : (0 : ℝ) ∈ g ⁻¹' interior Z := by simpa [g] using hxZ
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
    have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_lt_delta : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_delta
    have hgtZ : g t ∈ Z := interior_subset (hδ_ball ht_ball)
    have hgtX : g t ∈ X :=
      hconv hxX hu (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have hgap_le : inner ℝ (F (g t)) (x - g t) ≤ 0 := by
      rw [← hzero]
      exact inner_le_restrictedGap ⟨hgtX, hgtZ⟩ hbdd
    have hx_sub : x - g t = t • (x - u) := by
      dsimp only [g]
      module
    have hgt_nonpos : inner ℝ (F (g t)) (x - u) ≤ 0 := by
      rw [hx_sub, real_inner_smul_right] at hgap_le
      by_contra hlt
      push Not at hlt
      nlinarith
    have hu_sub : u - g t = (1 - t) • (u - x) := by
      dsimp only [g]
      module
    have hm := hmono u hu (g t) hgtX
    rw [hu_sub, real_inner_smul_right] at hm
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
    have hm' : 0 ≤ inner ℝ (F u - F (g t)) (u - x) := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hneg : u - x = -(x - u) := by abel
    rw [hneg, inner_sub_left, inner_neg_right, inner_neg_right] at hm'
    linarith
  · have hxXZ : x ∈ X ∩ Z := ⟨hxX, interior_subset hxZ⟩
    exact le_antisymm
      ((restrictedGap_le_iff ⟨x, hxXZ⟩ hbdd).mpr fun u hu ↦ hminty u hu.1)
      (restrictedGap_nonneg hxXZ hbdd)

/-- Restricted gap function specialized to a closed metric ball `Metric.closedBall y D`. -/
noncomputable def ballGap (X : Set E) (F : E → E) (y : E) (D : ℝ) (x : E) : ℝ :=
  restrictedGap X (Metric.closedBall y D) F x

/-- Definitional equality for `Papers.arxiv_2608_06182.ballGap`. -/
lemma ballGap_def (X : Set E) (F : E → E) (y : E) (D : ℝ) (x : E) :
    ballGap X F y D x = restrictedGap X (Metric.closedBall y D) F x :=
  rfl

/-- Nonnegativity of `ballGap X F y D x` when `x ∈ X ∩ Metric.closedBall y D` and the defining
image set is bounded above. -/
theorem ballGap_nonneg {X : Set E} {F : E → E} {y : E} {D : ℝ} {x : E}
    (hx : x ∈ X ∩ Metric.closedBall y D)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Metric.closedBall y D))) :
    0 ≤ ballGap X F y D x :=
  restrictedGap_nonneg hx hbdd

/-- Characterization of `ballGap X F y D x = 0` as Minty VIP optimality when `x` lies in `X` and
in the open ball `Metric.ball y D`. -/
theorem ballGap_eq_zero_iff_isMintyVIPSol {X : Set E} (hconv : Convex ℝ X)
    {F : E → E} (hmono : GameTheory.IsMonotoneOperatorOn X F) {y : E} {D : ℝ} {x : E}
    (hxX : x ∈ X) (hxB : x ∈ Metric.ball y D)
    (hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Metric.closedBall y D))) :
    ballGap X F y D x = 0 ↔ IsMintyVIPSol X F x :=
  restrictedGap_eq_zero_iff_isMintyVIPSol hconv hmono hxX
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hxB) hbdd

end DeterministicVIP

/-! ### Finite-Sum Model, Regularity Assumptions, and Averaged Iterates -/

section NormedRegularity

variable {E : Type*} [NormedAddCommGroup E]

/-- An operator `F : E → E` is `L`-Lipschitz on `X : Set E` if `0 < L` and
`‖F x - F y‖ ≤ L * ‖x - y‖` for all `x, y ∈ X`. -/
def IsLipschitzOn (X : Set E) (L : ℝ) (F : E → E) : Prop :=
  0 < L ∧ ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `Papers.arxiv_2608_06182.IsLipschitzOn`. -/
lemma isLipschitzOn_def (X : Set E) (L : ℝ) (F : E → E) :
    IsLipschitzOn X L F = (0 < L ∧ ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2608_06182.IsLipschitzOn`. -/
@[simp, grind =]
lemma isLipschitzOn_iff {X : Set E} {L : ℝ} {F : E → E} :
    IsLipschitzOn X L F ↔ 0 < L ∧ ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- The Lipschitz modulus `L` in `IsLipschitzOn X L F` is strictly positive. -/
lemma IsLipschitzOn.pos {X : Set E} {L : ℝ} {F : E → E} (h : IsLipschitzOn X L F) : 0 < L :=
  h.1

/-- Pointwise Lipschitz bound on `X` from `IsLipschitzOn X L F`. -/
lemma IsLipschitzOn.norm_sub_le {X : Set E} {L : ℝ} {F : E → E} (h : IsLipschitzOn X L F)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) : ‖F x - F y‖ ≤ L * ‖x - y‖ :=
  h.2 x hx y hy

/-- Any operator satisfying `IsLipschitzOn X L F` is continuous on `X`. -/
theorem IsLipschitzOn.continuousOn {X : Set E} {L : ℝ} {F : E → E} (h : IsLipschitzOn X L F) :
    ContinuousOn F X := by
  let K : NNReal := Real.toNNReal L
  have hlip : LipschitzOnWith K F X := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa only [K, Real.coe_toNNReal L h.pos.le, dist_eq_norm] using h.norm_sub_le hx hy
  exact hlip.continuousOn

/-- A family of sample operators `F_samp : ι → E → E` is uniformly `L`-Lipschitz on `X : Set E`
if `0 < L` and each `F_samp i` satisfies `‖F_samp i x - F_samp i y‖ ≤ L * ‖x - y‖` on `X`. -/
def IsUniformLipschitzOn {ι : Type*} (X : Set E) (L : ℝ) (F_samp : ι → E → E) : Prop :=
  0 < L ∧ ∀ i, ∀ x ∈ X, ∀ y ∈ X, ‖F_samp i x - F_samp i y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `Papers.arxiv_2608_06182.IsUniformLipschitzOn`. -/
lemma isUniformLipschitzOn_def {ι : Type*} (X : Set E) (L : ℝ) (F_samp : ι → E → E) :
    IsUniformLipschitzOn X L F_samp =
      (0 < L ∧ ∀ i, ∀ x ∈ X, ∀ y ∈ X, ‖F_samp i x - F_samp i y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2608_06182.IsUniformLipschitzOn`. -/
@[simp, grind =]
lemma isUniformLipschitzOn_iff {ι : Type*} {X : Set E} {L : ℝ} {F_samp : ι → E → E} :
    IsUniformLipschitzOn X L F_samp ↔
      0 < L ∧ ∀ i, ∀ x ∈ X, ∀ y ∈ X, ‖F_samp i x - F_samp i y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Each sample operator `F_samp i` of a uniformly `L`-Lipschitz family is `L`-Lipschitz on `X`. -/
lemma IsUniformLipschitzOn.isLipschitzOn {ι : Type*} {X : Set E} {L : ℝ}
    {F_samp : ι → E → E} (h : IsUniformLipschitzOn X L F_samp) (i : ι) :
    IsLipschitzOn X L (F_samp i) :=
  ⟨h.1, h.2 i⟩

/-- Pointwise squared-norm bound on sample evaluations for a uniformly `L`-Lipschitz finite
family of operators `F_samp : Fin n → E → E` on `X`. -/
theorem norm_sample_sq_le_of_uniformLipschitzOn {n : ℕ} [NeZero n]
    {X : Set E} {L : ℝ} {F_samp : Fin n → E → E} {xStar : E}
    (hxStar : xStar ∈ X) (hlip : IsUniformLipschitzOn X L F_samp)
    {x : E} (hx : x ∈ X) (i : Fin n) :
    ‖F_samp i x‖ ^ 2 ≤
      2 * L ^ 2 * ‖x - xStar‖ ^ 2 +
        2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) := by
  have hsplit : ‖F_samp i x‖ ≤ ‖F_samp i x - F_samp i xStar‖ + ‖F_samp i xStar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F_samp i x - F_samp i xStar) (F_samp i xStar)
  have hsq1 :
      ‖F_samp i x‖ ^ 2 ≤ 2 * ‖F_samp i x - F_samp i xStar‖ ^ 2 + 2 * ‖F_samp i xStar‖ ^ 2 := by
    have hnonneg : 0 ≤ (‖F_samp i x - F_samp i xStar‖ - ‖F_samp i xStar‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (F_samp i x)]
  have hlip_sq : ‖F_samp i x - F_samp i xStar‖ ^ 2 ≤ L ^ 2 * ‖x - xStar‖ ^ 2 := by
    have h0 := hlip.2 i x hx xStar hxStar
    have hnn : 0 ≤ ‖F_samp i x - F_samp i xStar‖ := norm_nonneg _
    nlinarith
  have hsup :
      ‖F_samp i xStar‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) :=
    Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j xStar‖ ^ 2) (Finset.mem_univ i)
  linarith

end NormedRegularity

section MeanAndAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite-sum mean operator `(n : ℝ)⁻¹ • ∑ i : Fin n, F_samp i x`. -/
noncomputable def meanOperator {n : ℕ} (F_samp : Fin n → E → E) (x : E) : E :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, F_samp i x

/-- Function-level definitional equality for `Papers.arxiv_2608_06182.meanOperator`. -/
lemma meanOperator_def {n : ℕ} (F_samp : Fin n → E → E) :
    meanOperator F_samp = fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, F_samp i x :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2608_06182.meanOperator`. -/
@[simp, grind =]
lemma meanOperator_apply {n : ℕ} (F_samp : Fin n → E → E) (x : E) :
    meanOperator F_samp x = ((n : ℝ)⁻¹) • ∑ i : Fin n, F_samp i x :=
  rfl

/-- Uniform `L`-Lipschitzness of a finite family `F_samp : Fin n → E → E` (`n ≠ 0`) implies
`L`-Lipschitzness of `meanOperator F_samp` on `X`. -/
theorem IsUniformLipschitzOn.isLipschitzOn_meanOperator {n : ℕ} [NeZero n]
    {X : Set E} {L : ℝ} {F_samp : Fin n → E → E} (h : IsUniformLipschitzOn X L F_samp) :
    IsLipschitzOn X L (meanOperator F_samp) := by
  refine ⟨h.1, fun x hx y hy ↦ ?_⟩
  rw [meanOperator_apply, meanOperator_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum : ∑ i : Fin n, ‖F_samp i x - F_samp i y‖ ≤ (n : ℝ) * (L * ‖x - y‖) := by
    calc ∑ i : Fin n, ‖F_samp i x - F_samp i y‖
        ≤ ∑ _i : Fin n, L * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ h.2 i x hx y hy
      _ = (n : ℝ) * (L * ‖x - y‖) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (F_samp i x - F_samp i y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F_samp i x - F_samp i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = L * ‖x - y‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Unweighted ergodic average `((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), u k`. -/
noncomputable def ergodicAvg (u : ℕ → E) (N : ℕ) : E :=
  ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), u k

/-- Definitional equality for `Papers.arxiv_2608_06182.ergodicAvg`. -/
lemma ergodicAvg_def (u : ℕ → E) (N : ℕ) :
    ergodicAvg u N = ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), u k :=
  rfl

/-- Step-size weighted average
`(∑ k ∈ Finset.range (N + 1), γ k)⁻¹ • ∑ k ∈ Finset.range (N + 1), γ k • u k`. -/
noncomputable def weightedAvg (γ : ℕ → ℝ) (u : ℕ → E) (N : ℕ) : E :=
  (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ • ∑ k ∈ Finset.range (N + 1), γ k • u k

/-- Definitional equality for `Papers.arxiv_2608_06182.weightedAvg`. -/
lemma weightedAvg_def (γ : ℕ → ℝ) (u : ℕ → E) (N : ℕ) :
    weightedAvg γ u N =
      (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ • ∑ k ∈ Finset.range (N + 1), γ k • u k :=
  rfl

/-- The ergodic average of points lying in a convex set `X` remains in `X`. -/
theorem ergodicAvg_mem_convex {X : Set E} (hconv : Convex ℝ X) {u : ℕ → E} {N : ℕ}
    (hu : ∀ k ∈ Finset.range (N + 1), u k ∈ X) :
    ergodicAvg u N ∈ X := by
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hsum_w : ∑ _k ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hpos.ne'
  have hmem := hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) hsum_w hu
  simpa only [ergodicAvg_def, Finset.smul_sum] using hmem

/-- A nonnegative weighted average with strictly positive total weight of points in a convex set
`X` remains in `X`. -/
theorem weightedAvg_mem_convex {X : Set E} (hconv : Convex ℝ X) {γ : ℕ → ℝ} {u : ℕ → E} {N : ℕ}
    (hγ : ∀ k ∈ Finset.range (N + 1), 0 ≤ γ k)
    (hpos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    (hu : ∀ k ∈ Finset.range (N + 1), u k ∈ X) :
    weightedAvg γ u N ∈ X := by
  let S : ℝ := ∑ k ∈ Finset.range (N + 1), γ k
  have hsum_w : ∑ k ∈ Finset.range (N + 1), γ k / S = 1 := by
    rw [← Finset.sum_div]
    exact div_self hpos.ne'
  have hmem := hconv.sum_mem (fun k hk ↦ div_nonneg (hγ k hk) hpos.le) hsum_w hu
  have hrew : ∑ k ∈ Finset.range (N + 1), (γ k / S) • u k = weightedAvg γ u N := by
    rw [weightedAvg_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_inv_mul, mul_smul]
  rwa [hrew] at hmem

end MeanAndAverages

section QuasiStrictAndSEG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is quasi-strictly monotone on `X : Set E` if for every Minty VIP
solution `xStar` and every non-solution `x ∈ X`, `0 < inner ℝ (F x) (x - xStar)`. -/
def IsQuasiStrictlyMonotoneOn (X : Set E) (F : E → E) : Prop :=
  ∀ xStar, IsMintyVIPSol X F xStar → ∀ x ∈ X, ¬ IsMintyVIPSol X F x →
    0 < inner ℝ (F x) (x - xStar)

/-- Definitional equality for `Papers.arxiv_2608_06182.IsQuasiStrictlyMonotoneOn`. -/
lemma isQuasiStrictlyMonotoneOn_def (X : Set E) (F : E → E) :
    IsQuasiStrictlyMonotoneOn X F =
      (∀ xStar, IsMintyVIPSol X F xStar → ∀ x ∈ X, ¬ IsMintyVIPSol X F x →
        0 < inner ℝ (F x) (x - xStar)) :=
  rfl

/-- Logical equivalence unfolding
`Papers.arxiv_2608_06182.IsQuasiStrictlyMonotoneOn`. -/
@[simp, grind =]
lemma isQuasiStrictlyMonotoneOn_iff {X : Set E} {F : E → E} :
    IsQuasiStrictlyMonotoneOn X F ↔
      ∀ xStar, IsMintyVIPSol X F xStar → ∀ x ∈ X, ¬ IsMintyVIPSol X F x →
        0 < inner ℝ (F x) (x - xStar) :=
  Iff.rfl

private lemma sSup_const_mul_image {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun t : ℝ ↦ c * t) '' S) = c * sSup S := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ht) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have himg : ((fun t : ℝ ↦ (0 : ℝ) * t) '' S) = {0} := by
        ext y
        obtain ⟨t, ht⟩ := hne
        simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨t, ht, hy.symm⟩⟩
      rw [himg, csSup_singleton, zero_mul]
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le hne fun t ht ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have hbdd' : BddAbove ((fun t : ℝ ↦ c * t) '' S) :=
        ⟨c * sSup S, by
          rintro _ ⟨s, hs, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hs) hc⟩
      exact le_csSup hbdd' ⟨t, ht, rfl⟩

private lemma inner_ergodicAvg_sub (y : E) (u : ℕ → E) (N : ℕ) (w : E) :
    inner ℝ y (ergodicAvg u N - w) =
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), inner ℝ y (u k - w) := by
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hsub : ergodicAvg u N - w =
      ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (u k - w) := by
    symm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ hpos.ne', one_smul, ergodicAvg_def]
  rw [hsub, real_inner_smul_right, inner_sum]

private lemma inner_weightedAvg_sub (y : E) (γ : ℕ → ℝ) (u : ℕ → E) (N : ℕ) (w : E)
    (hS : ∑ k ∈ Finset.range (N + 1), γ k ≠ 0) :
    inner ℝ y (weightedAvg γ u N - w) =
      (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ *
        ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ y (u k - w) := by
  let S : ℝ := ∑ k ∈ Finset.range (N + 1), γ k
  have hsub : weightedAvg γ u N - w =
      S⁻¹ • ∑ k ∈ Finset.range (N + 1), γ k • (u k - w) := by
    symm
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, show S⁻¹ * ∑ i ∈ Finset.range (N + 1), γ i = 1 from inv_mul_cancel₀ hS,
      one_smul, weightedAvg_def]
  rw [hsub, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right]

/-- Exact representation of the restricted gap at an ergodic average as the scaled supremum of
summed gap inner products. -/
theorem restrictedGap_ergodicAvg_eq {X Z : Set E} {F : E → E} (u : ℕ → E) (N : ℕ)
    (hne : (X ∩ Z).Nonempty)
    (hbdd : BddAbove ((fun w ↦ ∑ k ∈ Finset.range (N + 1), inner ℝ (F w) (u k - w)) '' (X ∩ Z))) :
    restrictedGap X Z F (ergodicAvg u N) =
      ((N + 1 : ℝ)⁻¹) *
        sSup ((fun w ↦ ∑ k ∈ Finset.range (N + 1), inner ℝ (F w) (u k - w)) '' (X ∩ Z)) := by
  have himg :
      (fun w ↦ inner ℝ (F w) (ergodicAvg u N - w)) '' (X ∩ Z) =
        ((fun t : ℝ ↦ ((N + 1 : ℝ)⁻¹) * t) ''
          ((fun w ↦ ∑ k ∈ Finset.range (N + 1), inner ℝ (F w) (u k - w)) '' (X ∩ Z))) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨∑ k ∈ Finset.range (N + 1), inner ℝ (F w) (u k - w), ⟨w, hw, rfl⟩,
        (inner_ergodicAvg_sub (F w) u N w).symm⟩
    · rintro ⟨t, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, inner_ergodicAvg_sub (F w) u N w⟩
  rw [restrictedGap_def, himg]
  exact sSup_const_mul_image (by positivity) (hne.image _) hbdd

/-- Uniform-in-`w` summed inner product bound for the restricted gap at an ergodic average. -/
theorem restrictedGap_ergodicAvg_le_of_sum_le {X Z : Set E} {F : E → E} {u : ℕ → E} {N : ℕ}
    {B : ℝ} (hne : (X ∩ Z).Nonempty)
    (hB : ∀ w ∈ X ∩ Z, ∑ k ∈ Finset.range (N + 1), inner ℝ (F w) (u k - w) ≤ B) :
    restrictedGap X Z F (ergodicAvg u N) ≤ ((N + 1 : ℝ)⁻¹) * B := by
  rw [restrictedGap_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [inner_ergodicAvg_sub]
  exact mul_le_mul_of_nonneg_left (hB w hw) (by positivity)

/-- Discrete Jensen inequality for `restrictedGap` at an unweighted ergodic average. -/
theorem restrictedGap_ergodicAvg_le {X Z : Set E} {F : E → E} (u : ℕ → E) (N : ℕ)
    (hne : (X ∩ Z).Nonempty)
    (hbdd : ∀ k ∈ Finset.range (N + 1),
      BddAbove ((fun w ↦ inner ℝ (F w) (u k - w)) '' (X ∩ Z))) :
    restrictedGap X Z F (ergodicAvg u N) ≤
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), restrictedGap X Z F (u k) := by
  refine restrictedGap_ergodicAvg_le_of_sum_le hne fun w hw ↦ ?_
  exact Finset.sum_le_sum fun k hk ↦ inner_le_restrictedGap hw (hbdd k hk)

/-- Exact representation of the restricted gap at a weighted average with positive weight sum. -/
theorem restrictedGap_weightedAvg_eq {X Z : Set E} {F : E → E} (γ : ℕ → ℝ) (u : ℕ → E)
    (N : ℕ) (hne : (X ∩ Z).Nonempty) (hpos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    (hbdd : BddAbove ((fun w ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (F w) (u k - w)) ''
      (X ∩ Z))) :
    restrictedGap X Z F (weightedAvg γ u N) =
      (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ *
        sSup ((fun w ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (F w) (u k - w)) '' (X ∩ Z)) := by
  have himg :
      (fun w ↦ inner ℝ (F w) (weightedAvg γ u N - w)) '' (X ∩ Z) =
        ((fun t : ℝ ↦ (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ * t) ''
          ((fun w ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (F w) (u k - w)) '' (X ∩ Z))) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (F w) (u k - w), ⟨w, hw, rfl⟩,
        (inner_weightedAvg_sub (F w) γ u N w hpos.ne').symm⟩
    · rintro ⟨t, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, inner_weightedAvg_sub (F w) γ u N w hpos.ne'⟩
  rw [restrictedGap_def, himg]
  exact sSup_const_mul_image (inv_nonneg.mpr hpos.le) (hne.image _) hbdd

/-- Uniform-in-`w` weighted sum bound for the restricted gap at a weighted average. -/
theorem restrictedGap_weightedAvg_le_of_sum_le {X Z : Set E} {F : E → E} {γ : ℕ → ℝ}
    {u : ℕ → E} {N : ℕ} {B : ℝ} (hne : (X ∩ Z).Nonempty)
    (hpos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    (hB : ∀ w ∈ X ∩ Z, ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (F w) (u k - w) ≤ B) :
    restrictedGap X Z F (weightedAvg γ u N) ≤ (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ * B := by
  rw [restrictedGap_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [inner_weightedAvg_sub (F w) γ u N w hpos.ne']
  exact mul_le_mul_of_nonneg_left (hB w hw) (inv_nonneg.mpr hpos.le)

/-- Discrete Jensen inequality for `restrictedGap` at a nonnegative weighted average. -/
theorem restrictedGap_weightedAvg_le {X Z : Set E} {F : E → E} (γ : ℕ → ℝ) (u : ℕ → E)
    (N : ℕ) (hne : (X ∩ Z).Nonempty)
    (hγ : ∀ k ∈ Finset.range (N + 1), 0 ≤ γ k)
    (hpos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    (hbdd : ∀ k ∈ Finset.range (N + 1),
      BddAbove ((fun w ↦ inner ℝ (F w) (u k - w)) '' (X ∩ Z))) :
    restrictedGap X Z F (weightedAvg γ u N) ≤
      (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ *
        ∑ k ∈ Finset.range (N + 1), γ k * restrictedGap X Z F (u k) := by
  refine restrictedGap_weightedAvg_le_of_sum_le hne hpos fun w hw ↦ ?_
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_left (inner_le_restrictedGap hw (hbdd k hk)) (hγ k hk)

/-! ### SEG Recursions and Deterministic One-Step Key Bound -/

/-- The stochastic extragradient iterate sequence `x_k` on a nonempty complete convex set `X`,
with extrapolation sample indices `iSeq`, update sample indices `iHatSeq`, and step-sizes
`γHat, γ`. Taking `iHatSeq = iSeq` gives same-sample SEG (`S-SEG`). -/
noncomputable def segIter {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) : ℕ → Ω → E
  | 0, ω => x0 ω
  | k + 1, ω =>
    let xk := segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω
    let xhat := GameTheory.hilbertProjection X hne hcomp hconv
      (xk - γHat k • F_samp (iSeq k ω) xk)
    GameTheory.hilbertProjection X hne hcomp hconv (xk - γ k • F_samp (iHatSeq k ω) xhat)

/-- The stochastic extragradient extrapolated iterate `x̂_k = Π_X(x_k - γ̂_k F(x_k; ξ_{i_k}))`. -/
noncomputable def segExtrap {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) : E :=
  let xk := segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω
  GameTheory.hilbertProjection X hne hcomp hconv (xk - γHat k • F_samp (iSeq k ω) xk)

/-- Pattern-matching characterization of `Papers.arxiv_2608_06182.segIter`. -/
lemma segIter_def {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) :
    segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω =
      match k with
      | 0 => x0 ω
      | m + 1 =>
        GameTheory.hilbertProjection X hne hcomp hconv
          (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω -
            γ m • F_samp (iHatSeq m ω)
              (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω)) := by
  cases k <;> rfl

/-- Definitional equality for `Papers.arxiv_2608_06182.segExtrap`. -/
lemma segExtrap_def {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) :
    segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω =
      GameTheory.hilbertProjection X hne hcomp hconv
        (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω -
          γHat k • F_samp (iSeq k ω)
            (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω)) :=
  rfl

/-- Initial value of `Papers.arxiv_2608_06182.segIter` at step `0`. -/
@[simp]
lemma segIter_zero {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (ω : Ω) :
    segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 0 ω = x0 ω :=
  rfl

/-- Update-step recursion for `Papers.arxiv_2608_06182.segIter` at step `k + 1`. -/
@[simp]
lemma segIter_succ {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) :
    segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 (k + 1) ω =
      GameTheory.hilbertProjection X hne hcomp hconv
        (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω -
          γ k • F_samp (iHatSeq k ω)
            (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω)) :=
  rfl

/-- Expansion of `Papers.arxiv_2608_06182.segExtrap` in terms of `segIter`. -/
lemma segExtrap_eq {Ω ι : Type*} (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) :
    segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω =
      GameTheory.hilbertProjection X hne hcomp hconv
        (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω -
          γHat k • F_samp (iSeq k ω)
            (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω)) :=
  rfl

/-- Every iterate `segIter ... k ω` belongs to `X` provided the initialization `x0 ω` lies in
`X`. -/
@[simp]
lemma segIter_mem {Ω ι : Type*} {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    {x0 : Ω → E} {ω : Ω} (hx0 : x0 ω ∈ X) (k : ℕ) :
    segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω ∈ X := by
  cases k with
  | zero => exact hx0
  | succ m => exact GameTheory.hilbertProjection_mem X hne hcomp hconv _

/-- Every extrapolated iterate `segExtrap ... k ω` belongs to `X`. -/
@[simp]
lemma segExtrap_mem {Ω ι : Type*} {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    (x0 : Ω → E) (k : ℕ) (ω : Ω) :
    segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω ∈ X :=
  GameTheory.hilbertProjection_mem X hne hcomp hconv _

/-- Deterministic one-step projection inequality for extragradient updates onto a nonempty
complete convex set `X`. -/
theorem seg_first_key_bound {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (x_k g_ext g_upd : E) (γ_hat γ : ℝ) {u : E} (hu : u ∈ X) :
    let x_hat := GameTheory.hilbertProjection X hne hcomp hconv (x_k - γ_hat • g_ext)
    let x_next := GameTheory.hilbertProjection X hne hcomp hconv (x_k - γ • g_upd)
    0 ≤ (1 / 2 : ℝ) * (‖u - x_k‖ ^ 2 - ‖u - x_next‖ ^ 2) -
        (1 / 2 : ℝ) * ‖x_next - x_hat‖ ^ 2 -
        (1 / 2 : ℝ) * ‖x_hat - x_k‖ ^ 2 +
        inner ℝ (γ_hat • g_ext - γ • g_upd) (x_next - x_hat) -
        γ * inner ℝ g_upd (x_hat - u) := by
  intro x_hat x_next
  have hx_next_mem : x_next ∈ X := GameTheory.hilbertProjection_mem X hne hcomp hconv _
  have hproj1 :
      inner ℝ ((x_k - γ_hat • g_ext) - x_hat) (x_next - x_hat) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv _ hx_next_mem
  have hproj2 :
      inner ℝ ((x_k - γ • g_upd) - x_next) (u - x_next) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv _ hu
  have hid1 : (x_k - γ_hat • g_ext) - x_hat = -(x_hat - x_k) - γ_hat • g_ext := by abel
  have hid2 : (x_k - γ • g_upd) - x_next = -(x_next - x_k) - γ • g_upd := by abel
  rw [hid1, inner_sub_left, inner_neg_left] at hproj1
  rw [hid2, inner_sub_left, inner_neg_left] at hproj2
  have hpol1 :
      ‖x_next - x_k‖ ^ 2 =
        ‖x_next - x_hat‖ ^ 2 + 2 * inner ℝ (x_hat - x_k) (x_next - x_hat) + ‖x_hat - x_k‖ ^ 2 := by
    have hsplit : x_next - x_k = (x_next - x_hat) + (x_hat - x_k) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm (x_next - x_hat) (x_hat - x_k)]
  have hpol2 :
      ‖u - x_k‖ ^ 2 =
        ‖u - x_next‖ ^ 2 + 2 * inner ℝ (x_next - x_k) (u - x_next) + ‖x_next - x_k‖ ^ 2 := by
    have hsplit : u - x_k = (u - x_next) + (x_next - x_k) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm (u - x_next) (x_next - x_k)]
  have hlin :
      inner ℝ (γ_hat • g_ext) (x_next - x_hat) + inner ℝ (γ • g_upd) (u - x_next) =
        inner ℝ (γ_hat • g_ext - γ • g_upd) (x_next - x_hat) - γ * inner ℝ g_upd (x_hat - u) := by
    have hu_split : u - x_next = -(x_next - x_hat) - (x_hat - u) := by abel
    rw [hu_split]
    simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_smul_left]
    ring
  linarith

/-- One-step deterministic projection inequality specialized to `segIter` and `segExtrap`. -/
theorem segIter_first_key_bound {Ω ι : Type*} {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) (F_samp : ι → E → E)
    (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι) (x0 : Ω → E)
    (k : ℕ) (ω : Ω) {u : E} (hu : u ∈ X) :
    0 ≤ (1 / 2 : ℝ) *
          (‖u - segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω‖ ^ 2 -
           ‖u - segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 (k + 1) ω‖ ^ 2) -
        (1 / 2 : ℝ) *
          ‖segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 (k + 1) ω -
           segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω‖ ^ 2 -
        (1 / 2 : ℝ) *
          ‖segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω -
           segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω‖ ^ 2 +
        inner ℝ
          (γHat k • F_samp (iSeq k ω)
             (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω) -
           γ k • F_samp (iHatSeq k ω)
             (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω))
          (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 (k + 1) ω -
           segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω) -
        γ k * inner ℝ
          (F_samp (iHatSeq k ω)
             (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω))
          (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω - u) :=
  seg_first_key_bound hne hcomp hconv
    (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω)
    (F_samp (iSeq k ω) (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω))
    (F_samp (iHatSeq k ω) (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω))
    (γHat k) (γ k) hu

end QuasiStrictAndSEG

/-! ### Probabilistic Definitions, Jensen Gap Inequality, and Variance Bounds -/

section GapJensen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Jensen inequality for the restricted gap function under Bochner expectation on a probability
space: `restrictedGap X Z F (∫ ω, g ω ∂μ) ≤ ∫ ω, restrictedGap X Z F (g ω) ∂μ`. -/
theorem restrictedGap_integral_le_integral_restrictedGap {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Z : Set E} {F : E → E} {g : Ω → E}
    (hne : (X ∩ Z).Nonempty) (hg : Integrable g μ)
    (hgap : Integrable (fun ω ↦ restrictedGap X Z F (g ω)) μ)
    (hbdd : ∀ ω, BddAbove ((fun u ↦ inner ℝ (F u) (g ω - u)) '' (X ∩ Z))) :
    restrictedGap X Z F (∫ ω, g ω ∂μ) ≤ ∫ ω, restrictedGap X Z F (g ω) ∂μ := by
  rw [restrictedGap_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have h_eq :
      inner ℝ (F u) ((∫ ω, g ω ∂μ) - u) = ∫ ω, inner ℝ (F u) (g ω - u) ∂μ := by
    have hconst : ∫ _ : Ω, u ∂μ = u := by simp [integral_const]
    have hint_sub : Integrable (fun ω ↦ g ω - u) μ := hg.sub (integrable_const u)
    calc inner ℝ (F u) ((∫ ω, g ω ∂μ) - u)
        = inner ℝ (F u) (∫ ω, (g ω - u) ∂μ) := by
          rw [integral_sub hg (integrable_const u), hconst]
      _ = (innerSL ℝ (F u)) (∫ ω, (g ω - u) ∂μ) := rfl
      _ = ∫ ω, (innerSL ℝ (F u)) (g ω - u) ∂μ :=
          ((innerSL ℝ (F u)).integral_comp_comm hint_sub).symm
      _ = ∫ ω, inner ℝ (F u) (g ω - u) ∂μ := rfl
  rw [h_eq]
  have hint_in : Integrable (fun ω ↦ inner ℝ (F u) (g ω - u)) μ :=
    (innerSL ℝ (F u)).integrable_comp (hg.sub (integrable_const u))
  exact integral_mono hint_in hgap fun ω ↦ inner_le_restrictedGap hu (hbdd ω)

end GapJensen

section UnbiasedDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Unbiased stochastic oracle condition with respect to a filtration `ℱ`: each sample
evaluation `F_samp (idx k ω) (x k ω)` and mean evaluation `F (x k ω)` are integrable, and
`μ[fun ω ↦ F_samp (idx k ω) (x k ω) | ℱ k] =ᵐ[μ] fun ω ↦ F (x k ω)`. -/
def IsUnbiasedOracle (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E) (F_samp : ι → E → E)
    (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) : Prop :=
  (∀ k, Integrable (fun ω ↦ F_samp (idx k ω) (x k ω)) μ) ∧
  (∀ k, Integrable (fun ω ↦ F (x k ω)) μ) ∧
  ∀ k, μ[fun ω ↦ F_samp (idx k ω) (x k ω) | ℱ k] =ᵐ[μ] fun ω ↦ F (x k ω)

/-- Definitional equality for `Papers.arxiv_2608_06182.IsUnbiasedOracle`. -/
lemma isUnbiasedOracle_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E) (F_samp : ι → E → E)
    (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) :
    IsUnbiasedOracle μ ℱ F F_samp x idx =
      ((∀ k, Integrable (fun ω ↦ F_samp (idx k ω) (x k ω)) μ) ∧
       (∀ k, Integrable (fun ω ↦ F (x k ω)) μ) ∧
       ∀ k, μ[fun ω ↦ F_samp (idx k ω) (x k ω) | ℱ k] =ᵐ[μ] fun ω ↦ F (x k ω)) := rfl

/-- Logical equivalence unfolding `Papers.arxiv_2608_06182.IsUnbiasedOracle`. -/
@[simp, grind =]
lemma isUnbiasedOracle_iff {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} :
    IsUnbiasedOracle μ ℱ F F_samp x idx ↔
      (∀ k, Integrable (fun ω ↦ F_samp (idx k ω) (x k ω)) μ) ∧
      (∀ k, Integrable (fun ω ↦ F (x k ω)) μ) ∧
      ∀ k, μ[fun ω ↦ F_samp (idx k ω) (x k ω) | ℱ k] =ᵐ[μ] fun ω ↦ F (x k ω) := Iff.rfl

/-- Integrability of sample evaluations `F_samp (idx k ω) (x k ω)` from `IsUnbiasedOracle`. -/
lemma IsUnbiasedOracle.integrable_sample {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι}
    (h : IsUnbiasedOracle μ ℱ F F_samp x idx) (k : ℕ) :
    Integrable (fun ω ↦ F_samp (idx k ω) (x k ω)) μ := h.1 k

/-- Integrability of mean evaluations `F (x k ω)` from `IsUnbiasedOracle`. -/
lemma IsUnbiasedOracle.integrable_mean {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι}
    (h : IsUnbiasedOracle μ ℱ F F_samp x idx) (k : ℕ) :
    Integrable (fun ω ↦ F (x k ω)) μ := h.2.1 k

/-- Conditional expectation equality from `IsUnbiasedOracle`. -/
lemma IsUnbiasedOracle.condExp_ae_eq {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι}
    (h : IsUnbiasedOracle μ ℱ F F_samp x idx) (k : ℕ) :
    μ[fun ω ↦ F_samp (idx k ω) (x k ω) | ℱ k] =ᵐ[μ] fun ω ↦ F (x k ω) := h.2.2 k

end UnbiasedDef

section VarianceDefs

variable {E : Type*} [NormedAddCommGroup E] {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Uniform conditional variance bound `σ ^ 2` with respect to a filtration `ℱ`. -/
def HasBoundedVariance (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E) (F_samp : ι → E → E)
    (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
  (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
  ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2

/-- Definitional equality for `Papers.arxiv_2608_06182.HasBoundedVariance`. -/
lemma hasBoundedVariance_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E)
    (F_samp : ι → E → E) (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) (σ : ℝ) :
    HasBoundedVariance μ ℱ F F_samp x idx σ =
      (0 ≤ σ ∧
       (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
       ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2608_06182.HasBoundedVariance`. -/
@[simp, grind =]
lemma hasBoundedVariance_iff {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {σ : ℝ} :
    HasBoundedVariance μ ℱ F F_samp x idx σ ↔
      0 ≤ σ ∧
      (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
      ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 :=
  Iff.rfl

/-- Nonnegativity of `σ` in `HasBoundedVariance`. -/
lemma HasBoundedVariance.nonneg {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {σ : ℝ}
    (h : HasBoundedVariance μ ℱ F F_samp x idx σ) : 0 ≤ σ := h.1

/-- Integrability of the squared stochastic error from `HasBoundedVariance`. -/
lemma HasBoundedVariance.integrable_sq {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {σ : ℝ}
    (h : HasBoundedVariance μ ℱ F F_samp x idx σ) (k : ℕ) :
    Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ := h.2.1 k

/-- Conditional second-moment bound from `HasBoundedVariance`. -/
lemma HasBoundedVariance.condExp_le {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {σ : ℝ}
    (h : HasBoundedVariance μ ℱ F F_samp x idx σ) (k : ℕ) :
    μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := h.2.2 k

/-- Generalized conditional variance bound `A * ‖x_k - xStar‖ ^ 2 + σ ^ 2` with respect to a
filtration `ℱ`. -/
def HasGeneralizedVarianceBound (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E)
    (F_samp : ι → E → E) (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) (xStar : E) (A σ : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ σ ∧
  (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
  ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun ω ↦ A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2

/-- Definitional equality for
`Papers.arxiv_2608_06182.HasGeneralizedVarianceBound`. -/
lemma hasGeneralizedVarianceBound_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E)
    (F_samp : ι → E → E) (x : ℕ → Ω → E) (idx : ℕ → Ω → ι) (xStar : E) (A σ : ℝ) :
    HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ =
      (0 ≤ A ∧ 0 ≤ σ ∧
       (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
       ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
         fun ω ↦ A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2) := rfl

/-- Logical equivalence unfolding
`Papers.arxiv_2608_06182.HasGeneralizedVarianceBound`. -/
@[simp, grind =]
lemma hasGeneralizedVarianceBound_iff {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} {A σ : ℝ} :
    HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ ↔
      0 ≤ A ∧ 0 ≤ σ ∧
      (∀ k, Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ) ∧
      ∀ k, μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2 := Iff.rfl

/-- Nonnegativity of `A` in `HasGeneralizedVarianceBound`. -/
lemma HasGeneralizedVarianceBound.nonneg_A {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} {A σ : ℝ}
    (h : HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ) : 0 ≤ A := h.1

/-- Nonnegativity of `σ` in `HasGeneralizedVarianceBound`. -/
lemma HasGeneralizedVarianceBound.nonneg_sigma {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} {A σ : ℝ}
    (h : HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ) : 0 ≤ σ := h.2.1

/-- Integrability of the squared stochastic error from `HasGeneralizedVarianceBound`. -/
lemma HasGeneralizedVarianceBound.integrable_sq {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} {A σ : ℝ}
    (h : HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ) (k : ℕ) :
    Integrable (fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2) μ := h.2.2.1 k

/-- Conditional second-moment bound from `HasGeneralizedVarianceBound`. -/
lemma HasGeneralizedVarianceBound.condExp_le {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} {A σ : ℝ}
    (h : HasGeneralizedVarianceBound μ ℱ F F_samp x idx xStar A σ) (k : ℕ) :
    μ[fun ω ↦ ‖F (x k ω) - F_samp (idx k ω) (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2 := h.2.2.2 k

end VarianceDefs

section Adaptedness

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma stronglyMeasurable_sampleEval {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    {idx : Ω → ι} (hidx : Measurable[m] idx) {x : Ω → E} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := by
  have hm : Measurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := fun s hs ↦ by
    have hpre : (fun ω ↦ F_samp (idx ω) (x ω)) ⁻¹' s =
        ⋃ i : ι, (idx ⁻¹' {i} ∩ x ⁻¹' (F_samp i ⁻¹' s)) := by ext ω; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i)).inter
      (hx.measurable (hF i hs))
  exact hm.stronglyMeasurable

variable [InnerProductSpace ℝ E]
  {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma segIter_eq_restrict {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F_samp : ι → E → E) (γHat γ : ℕ → ℝ) (iSeq iHatSeq : ℕ → Ω → ι)
    {x0 : Ω → E} (hx0_mem : ∀ ω, x0 ω ∈ X) :
    let F' : ι → E → E := fun i z ↦ by classical exact if z ∈ X then F_samp i z else 0
    segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 =
      segIter X hne hcomp hconv F' γHat γ iSeq iHatSeq x0 ∧
    segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 =
      segExtrap X hne hcomp hconv F' γHat γ iSeq iHatSeq x0 := by
  classical
  let F' : ι → E → E := fun i z ↦ if z ∈ X then F_samp i z else 0
  have hiter :
      segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 =
        segIter X hne hcomp hconv F' γHat γ iSeq iHatSeq x0 := by
    ext k ω
    induction k generalizing ω with
    | zero => simp
    | succ m ih =>
      have hx_mem := segIter_mem hne hcomp hconv F' γHat γ iSeq iHatSeq (hx0_mem ω) m
      have hxhat_eq :
          segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω =
            segExtrap X hne hcomp hconv F' γHat γ iSeq iHatSeq x0 m ω := by
        simp only [segExtrap_eq, ih ω, F', hx_mem, ↓reduceIte]
      have hxhat_mem := segExtrap_mem hne hcomp hconv F' γHat γ iSeq iHatSeq x0 m ω
      simp only [segIter_succ, ih ω, hxhat_eq, F', hxhat_mem, ↓reduceIte]
  refine ⟨hiter, ?_⟩
  ext k ω
  have hx_mem := segIter_mem hne hcomp hconv F' γHat γ iSeq iHatSeq (hx0_mem ω) k
  simp only [segExtrap_eq, hiter, F', hx_mem, ↓reduceIte]

private lemma stronglyMeasurable_segExtrap_step {m : MeasurableSpace Ω}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i)) (γHat γ : ℕ → ℝ)
    {iSeq iHatSeq : ℕ → Ω → ι} (x0 : Ω → E) {k : ℕ}
    (hxk : StronglyMeasurable[m] (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k))
    (hidx : Measurable[m] (iSeq k)) :
    StronglyMeasurable[m] (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k) := by
  have hfx := stronglyMeasurable_sampleEval hF hidx hxk
  have hfn :
      segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k =
        fun ω ↦ GameTheory.hilbertProjection X hne hcomp hconv
          (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω -
            γHat k • F_samp (iSeq k ω)
              (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω)) := by
    ext ω; exact segExtrap_eq X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k ω
  rw [hfn]
  exact (GameTheory.continuous_hilbertProjection X hne hcomp hconv).comp_stronglyMeasurable
    (hxk.sub (hfx.const_smul (γHat k)))

/-- Strong adaptedness of `segIter` to `ℱ` when the filtration satisfies
`ℱ k ≤ ℱHat k ≤ ℱ (k + 1)`, sample operators are measurable, `iSeq` is `ℱHat`-adapted,
`iHatSeq k` is `ℱ (k + 1)`-measurable, and `x0` is `ℱ 0`-strongly measurable. -/
theorem stronglyAdapted_segIter {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k)
    (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1)) {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] x0) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0) := by
  intro k
  induction k with
  | zero =>
    have h0 : segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 0 = x0 := by
      ext ω; exact segIter_zero X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 ω
    rwa [h0]
  | succ m ih =>
    have hxhat := stronglyMeasurable_segExtrap_step hne hcomp hconv hF γHat γ x0
      (ih.mono (hle1 m)) (hi m)
    have hfxhat_succ := stronglyMeasurable_sampleEval hF (hiHat m) (hxhat.mono (hle2 m))
    have hfn :
        segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 (m + 1) =
          fun ω ↦ GameTheory.hilbertProjection X hne hcomp hconv
            (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω -
              γ m • F_samp (iHatSeq m ω)
                (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω)) := by
      ext ω; exact segIter_succ X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 m ω
    rw [hfn]
    exact (GameTheory.continuous_hilbertProjection X hne hcomp hconv).comp_stronglyMeasurable
      ((ih.mono (ℱ.mono m.le_succ)).sub (hfxhat_succ.const_smul (γ m)))

/-- Strong adaptedness of `segExtrap` to `ℱHat` under the same hypotheses as
`stronglyAdapted_segIter`. -/
theorem stronglyAdapted_segExtrap {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k)
    (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1)) {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] x0) :
    StronglyAdapted ℱHat (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0) := fun k ↦
  stronglyMeasurable_segExtrap_step hne hcomp hconv hF γHat γ x0
    ((stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF γHat γ hi hiHat hx0 k).mono (hle1 k))
    (hi k)

/-- Strong adaptedness of `segIter` when sample operators are continuous on `X` and `x0 ω ∈ X`. -/
theorem stronglyAdapted_segIter_of_continuousOn {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1)) {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : ι → E → E}
    (hF : ∀ i, ContinuousOn (F_samp i) X) (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι}
    (hi : Adapted ℱHat iSeq) (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] x0) (hx0_mem : ∀ ω, x0 ω ∈ X) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0) := by
  classical
  let F' : ι → E → E := fun i z ↦ if z ∈ X then F_samp i z else 0
  have hF'_meas : ∀ i, Measurable (F' i) := fun i ↦
    (hF i).measurable_piecewise continuous_zero.continuousOn hcomp.isClosed.measurableSet
  rw [(segIter_eq_restrict hne hcomp hconv F_samp γHat γ iSeq iHatSeq hx0_mem).1]
  exact stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF'_meas γHat γ hi hiHat hx0

/-- Strong adaptedness of `segExtrap` when sample operators are continuous on `X` and `x0 ω ∈ X`. -/
theorem stronglyAdapted_segExtrap_of_continuousOn {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1)) {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : ι → E → E}
    (hF : ∀ i, ContinuousOn (F_samp i) X) (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι}
    (hi : Adapted ℱHat iSeq) (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] x0) (hx0_mem : ∀ ω, x0 ω ∈ X) :
    StronglyAdapted ℱHat (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0) := by
  classical
  let F' : ι → E → E := fun i z ↦ if z ∈ X then F_samp i z else 0
  have hF'_meas : ∀ i, Measurable (F' i) := fun i ↦
    (hF i).measurable_piecewise continuous_zero.continuousOn hcomp.isClosed.measurableSet
  rw [(segIter_eq_restrict hne hcomp hconv F_samp γHat γ iSeq iHatSeq hx0_mem).2]
  exact stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF'_meas γHat γ hi hiHat hx0

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [InnerProductSpace ℝ E] in
private def succFiltration (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h 1)
  le' k := ℱ.le (k + 1)

/-- Strong adaptedness of `segIter` to `ℱ` when both `iSeq k` and `iHatSeq k` are
`ℱ (k + 1)`-measurable (covering `S-SEG` with `iHatSeq = iSeq`). -/
theorem stronglyAdapted_segIter_of_adapted_succ {ℱ : Filtration ℕ mΩ} {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : ι → E → E}
    (hF : ∀ i, Measurable (F_samp i)) (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    {x0 : Ω → E} (hx0 : StronglyMeasurable[ℱ 0] x0) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0) :=
  stronglyAdapted_segIter (ℱHat := succFiltration ℱ) (fun k ↦ ℱ.mono k.le_succ)
    (fun _ ↦ le_rfl) hne hcomp hconv hF γHat γ hi hiHat hx0

/-- `ℱ (k + 1)`-strong measurability of `segExtrap ... k` when both `iSeq k` and `iHatSeq k` are
`ℱ (k + 1)`-measurable (covering `S-SEG` with `iHatSeq = iSeq`). -/
theorem stronglyMeasurable_segExtrap_of_adapted_succ {ℱ : Filtration ℕ mΩ} {X : Set E}
    (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X) {F_samp : ι → E → E}
    (hF : ∀ i, Measurable (F_samp i)) (γHat γ : ℕ → ℝ) {iSeq iHatSeq : ℕ → Ω → ι}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    {x0 : Ω → E} (hx0 : StronglyMeasurable[ℱ 0] x0) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq x0 k) :=
  stronglyAdapted_segExtrap (ℱHat := succFiltration ℱ) (fun k ↦ ℱ.mono k.le_succ)
    (fun _ ↦ le_rfl) hne hcomp hconv hF γHat γ hi hiHat hx0 k

end Adaptedness

/-! ### Variance Bounds from Uniform Lipschitzness -/

section Proposition27Prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma two_mul_sup_norm_sq_nonneg {n : ℕ} [NeZero n] (F_samp : Fin n → E → E)
    (xStar : E) :
    0 ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2) := by
  have h0 : ‖F_samp 0 xStar‖ ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2) :=
    Finset.le_sup' (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2) (Finset.mem_univ 0)
  linarith [sq_nonneg ‖F_samp 0 xStar‖]

/-- Uniform `L`-Lipschitzness and unbiasedness on a finite-sum VIP imply a generalized variance
bound with `A = 2 * L ^ 2` and `σ = Real.sqrt (2 * max_i ‖F_samp i xStar‖ ^ 2)` for any adapted
`L^2` process taking values in `X`. -/
theorem uniformLipschitzOn_implies_generalizedVarianceBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {X : Set E} {L : ℝ}
    {F_samp : Fin n → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → Fin n} {xStar : E}
    (hxStar : xStar ∈ X) (hx_mem : ∀ k ω, x k ω ∈ X)
    (hx_adp : StronglyAdapted ℱ x) (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hlip : IsUniformLipschitzOn X L F_samp)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp x idx) :
    HasGeneralizedVarianceBound μ ℱ (meanOperator F_samp) F_samp x idx xStar
      (2 * L ^ 2)
      (Real.sqrt
        (2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2))) := by
  let σ_sq : ℝ :=
    2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2)
  have hσ_sq_nonneg : 0 ≤ σ_sq := two_mul_sup_norm_sq_nonneg F_samp xStar
  have hF_lip : IsLipschitzOn X L (meanOperator F_samp) := hlip.isLipschitzOn_meanOperator
  have h_meas_Z : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ meanOperator F_samp (x k ω)) := by
    intro k
    let x' : Ω → ↥X := fun ω ↦ ⟨x k ω, hx_mem k ω⟩
    have hx'_meas : Measurable[ℱ k] x' := (hx_adp k).measurable.subtype_mk
    exact ((continuousOn_iff_continuous_domRestrict.mp hF_lip.continuousOn).measurable.comp
      hx'_meas).stronglyMeasurable
  have h_L2_Z : ∀ k, MemLp (fun ω ↦ meanOperator F_samp (x k ω)) 2 μ := fun k ↦ by
    have hbound : ∀ᵐ ω ∂μ,
        ‖meanOperator F_samp (x k ω)‖ ≤
          L * ‖x k ω - xStar‖ + ‖meanOperator F_samp xStar‖ :=
      ae_of_all _ fun ω ↦ by
        calc ‖meanOperator F_samp (x k ω)‖
            ≤ ‖meanOperator F_samp (x k ω) - meanOperator F_samp xStar‖ +
                ‖meanOperator F_samp xStar‖ := norm_le_norm_sub_add _ _
          _ ≤ L * ‖x k ω - xStar‖ + ‖meanOperator F_samp xStar‖ := by
              gcongr; exact hF_lip.norm_sub_le (hx_mem k ω) hxStar
    exact ((((hx_L2 k).sub (memLp_const xStar)).norm.const_mul L).add (memLp_const _)).mono'
      ((h_meas_Z k).mono (ℱ.le k)).aestronglyMeasurable hbound
  have h_L2_Y : ∀ k, MemLp (fun ω ↦ F_samp (idx k ω) (x k ω)) 2 μ := fun k ↦ by
    have hY_meas := (hunb.integrable_sample k).aestronglyMeasurable
    have hx_sub_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hx_L2 k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
    have hY_sq_le : ∀ᵐ ω ∂μ,
        ‖‖F_samp (idx k ω) (x k ω)‖ ^ 2‖ ≤ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + σ_sq :=
      ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sample_sq_le_of_uniformLipschitzOn hxStar hlip (hx_mem k ω) (idx k ω)
    exact (memLp_two_iff_integrable_sq_norm hY_meas).mpr
      (((hx_sub_sq_int.const_mul (2 * L ^ 2)).add (integrable_const σ_sq)).mono'
        (hY_meas.norm.pow 2) hY_sq_le)
  refine ⟨by positivity, Real.sqrt_nonneg _, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact ((h_L2_Z k).sub (h_L2_Y k)).integrable_norm_pow (by norm_num)
  · let Z : Ω → E := fun ω ↦ meanOperator F_samp (x k ω)
    let Y : Ω → E := fun ω ↦ F_samp (idx k ω) (x k ω)
    have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
      (h_L2_Z k).integrable_norm_pow (by norm_num)
    have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
      (h_L2_Y k).integrable_norm_pow (by norm_num)
    have hZY_int : Integrable (fun ω ↦ inner ℝ (Z ω) (Y ω)) μ :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (h_L2_Z k) (h_L2_Y k))
    have h_exp :
        (fun ω ↦ ‖Z ω - Y ω‖ ^ 2) =
          ((fun ω ↦ ‖Z ω‖ ^ 2) - fun ω ↦ 2 * inner ℝ (Z ω) (Y ω)) + fun ω ↦ ‖Y ω‖ ^ 2 := by
      ext ω; simp [norm_sub_sq_real]
    have hcond_split :
        μ[fun ω ↦ ‖Z ω - Y ω‖ ^ 2 | ℱ k] =ᵐ[μ]
          (μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ k] - μ[fun ω ↦ 2 * inner ℝ (Z ω) (Y ω) | ℱ k]) +
            μ[fun ω ↦ ‖Y ω‖ ^ 2 | ℱ k] := by
      rw [h_exp]
      exact (condExp_add (hZ_sq_int.sub (hZY_int.const_mul 2)) hY_sq_int (ℱ k)).trans
        ((condExp_sub hZ_sq_int (hZY_int.const_mul 2) (ℱ k)).add EventuallyEq.rfl)
    have hcond_Z : μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ k] = fun ω ↦ ‖Z ω‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k) ((h_meas_Z k).norm.pow 2) hZ_sq_int
    have hcond_inner :
        μ[fun ω ↦ 2 * inner ℝ (Z ω) (Y ω) | ℱ k] =ᵐ[μ] fun ω ↦ 2 * ‖Z ω‖ ^ 2 := by
      have hsm : (fun ω ↦ 2 * inner ℝ (Z ω) (Y ω)) = (2 : ℝ) • fun ω ↦ inner ℝ (Z ω) (Y ω) := by
        ext ω; simp [smul_eq_mul]
      have hpull :
          μ[fun ω ↦ inner ℝ (Z ω) (Y ω) | ℱ k] =ᵐ[μ] fun ω ↦ inner ℝ (Z ω) (μ[Y | ℱ k] ω) :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (h_meas_Z k) hZY_int
          (hunb.integrable_sample k)
      rw [hsm]
      filter_upwards [condExp_smul (2 : ℝ) (fun ω ↦ inner ℝ (Z ω) (Y ω)) (ℱ k), hpull,
        hunb.condExp_ae_eq k] with ω h2 h1 hun
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h2, h1, hun, real_inner_self_eq_norm_sq]
    have hx_sub_sq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖x k ω - xStar‖ ^ 2) :=
      ((hx_adp k).sub stronglyMeasurable_const).norm.pow 2
    have hx_sub_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hx_L2 k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
    have hrhs_meas : StronglyMeasurable[ℱ k] (fun ω ↦ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + σ_sq) :=
      (hx_sub_sq_meas.const_mul (2 * L ^ 2)).add stronglyMeasurable_const
    have hrhs_int : Integrable (fun ω ↦ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + σ_sq) μ :=
      (hx_sub_sq_int.const_mul (2 * L ^ 2)).add (integrable_const σ_sq)
    have hcond_Y :
        μ[fun ω ↦ ‖Y ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * L ^ 2 * ‖x k ω - xStar‖ ^ 2 + σ_sq := by
      have hmono := condExp_mono (m := ℱ k) hY_sq_int hrhs_int
        (ae_of_all _ fun ω ↦
          norm_sample_sq_le_of_uniformLipschitzOn hxStar hlip (hx_mem k ω) (idx k ω))
      rwa [condExp_of_stronglyMeasurable (ℱ.le k) hrhs_meas hrhs_int] at hmono
    filter_upwards [hcond_split, hcond_inner, hcond_Y] with ω hs hi hy
    simp only [Pi.add_apply, Pi.sub_apply] at hs hi
    rw [hcond_Z] at hs
    rw [Real.sq_sqrt hσ_sq_nonneg]
    linarith [sq_nonneg ‖Z ω‖]

/-- On a domain `X` of bounded diameter `D`, uniform `L`-Lipschitzness and unbiasedness imply a
uniform bounded variance with
`σ = Real.sqrt (2 * L ^ 2 * D ^ 2 + 2 * max_i ‖F_samp i xStar‖ ^ 2)`. -/
theorem uniformLipschitzOn_implies_boundedVariance_of_compact
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {X : Set E} {L D : ℝ}
    {F_samp : Fin n → E → E} {x : ℕ → Ω → E} {idx : ℕ → Ω → Fin n} {xStar : E}
    (hxStar : xStar ∈ X) (hx_mem : ∀ k ω, x k ω ∈ X)
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    (hx_adp : StronglyAdapted ℱ x)
    (hlip : IsUniformLipschitzOn X L F_samp)
    (hunb : IsUnbiasedOracle μ ℱ (meanOperator F_samp) F_samp x idx) :
    HasBoundedVariance μ ℱ (meanOperator F_samp) F_samp x idx
      (Real.sqrt
        (2 * L ^ 2 * D ^ 2 +
          2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2))) := by
  let σ_sq : ℝ :=
    2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F_samp i xStar‖ ^ 2)
  have hσ_sq_nonneg : 0 ≤ σ_sq := two_mul_sup_norm_sq_nonneg F_samp xStar
  have hx_L2 : ∀ k, MemLp (x k) 2 μ := fun k ↦ by
    refine MemLp.of_bound ((hx_adp k).mono (ℱ.le k)).aestronglyMeasurable (D + ‖xStar‖)
      (ae_of_all _ fun ω ↦ ?_)
    calc ‖x k ω‖ ≤ ‖x k ω - xStar‖ + ‖xStar‖ := norm_le_norm_sub_add _ _
      _ ≤ D + ‖xStar‖ := by gcongr; exact hD _ (hx_mem k ω) _ hxStar
  have hgen :=
    uniformLipschitzOn_implies_generalizedVarianceBound hxStar hx_mem hx_adp hx_L2 hlip hunb
  have hrad_nonneg : 0 ≤ 2 * L ^ 2 * D ^ 2 + σ_sq := by positivity
  refine ⟨Real.sqrt_nonneg _, hgen.integrable_sq, fun k ↦ ?_⟩
  filter_upwards [hgen.condExp_le k] with ω hω
  have hdist_sq : ‖x k ω - xStar‖ ^ 2 ≤ D ^ 2 := by
    have hle := hD _ (hx_mem k ω) _ hxStar
    nlinarith [norm_nonneg (x k ω - xStar)]
  rw [Real.sq_sqrt hσ_sq_nonneg] at hω
  rw [Real.sq_sqrt hrad_nonneg]
  nlinarith [sq_nonneg L]

end Proposition27Prob

/-! ### Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private def skewSplitSample : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, x => x + GameTheory.planarSkew x
  | 1, x => -x + GameTheory.planarSkew x

private lemma meanOperator_skewSplitSample (x : EuclideanSpace ℝ (Fin 2)) :
    meanOperator skewSplitSample x = GameTheory.planarSkew x := by
  rw [meanOperator_apply, Fin.sum_univ_two]
  simp only [skewSplitSample, Nat.cast_ofNat]
  have hsum : (x + GameTheory.planarSkew x) + (-x + GameTheory.planarSkew x) =
      (2 : ℝ) • GameTheory.planarSkew x := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

/-- Joint non-vacuity witness on the closed unit ball `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`: `meanOperator skewSplitSample` equals `GameTheory.planarSkew`, is
monotone, admits `0` as a Minty VIP solution, `skewSplitSample` is uniformly `2`-Lipschitz, and
the deterministic one-step projection bound `seg_first_key_bound` holds nontrivially. -/
theorem exists_joint_seg_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (hne : X.Nonempty) (hcomp : IsComplete X)
      (hconv : Convex ℝ X) (F_samp : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      GameTheory.IsMonotoneOperatorOn X (meanOperator F_samp) ∧
      IsUniformLipschitzOn X 2 F_samp ∧
      IsMintyVIPSol X (meanOperator F_samp) 0 ∧
      ¬ IsMintyVIPSol X (meanOperator F_samp) (EuclideanSpace.single 0 1) ∧
      let x_k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let g_ext := F_samp 0 x_k
      let x_hat := GameTheory.hilbertProjection X hne hcomp hconv (x_k - (1 / 4 : ℝ) • g_ext)
      let g_upd := F_samp 1 x_hat
      let x_next := GameTheory.hilbertProjection X hne hcomp hconv (x_k - (1 / 4 : ℝ) • g_upd)
      0 ≤ (1 / 2 : ℝ) * (‖(0 : EuclideanSpace ℝ (Fin 2)) - x_k‖ ^ 2 -
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - x_next‖ ^ 2) -
          (1 / 2 : ℝ) * ‖x_next - x_hat‖ ^ 2 -
          (1 / 2 : ℝ) * ‖x_hat - x_k‖ ^ 2 +
          inner ℝ ((1 / 4 : ℝ) • g_ext - (1 / 4 : ℝ) • g_upd) (x_next - x_hat) -
          (1 / 4 : ℝ) * inner ℝ g_upd (x_hat - 0) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcomp : IsComplete X := Metric.isClosed_closedBall.isComplete
  have hconv : Convex ℝ X := convex_closedBall 0 1
  have hmono : GameTheory.IsMonotoneOperatorOn X (meanOperator skewSplitSample) := by
    intro x hx y hy
    simpa only [meanOperator_skewSplitSample] using
      GameTheory.isMonotoneOperatorOn_planarSkew X x hx y hy
  have hlip : IsUniformLipschitzOn X 2 skewSplitSample := by
    refine ⟨by norm_num, fun i x hx y hy ↦ ?_⟩
    have hskew : ‖GameTheory.planarSkew x - GameTheory.planarSkew y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using (GameTheory.lipschitzOnWith_one_planarSkew X).dist_le_mul x hx y hy
    fin_cases i
    · dsimp
      rw [show skewSplitSample 0 x - skewSplitSample 0 y =
          (x - y) + (GameTheory.planarSkew x - GameTheory.planarSkew y) by
        simp only [skewSplitSample]; abel]
      linarith [norm_add_le (x - y) (GameTheory.planarSkew x - GameTheory.planarSkew y)]
    · dsimp
      rw [show skewSplitSample 1 x - skewSplitSample 1 y =
          -(x - y) + (GameTheory.planarSkew x - GameTheory.planarSkew y) by
        simp only [skewSplitSample]; abel]
      have htri := norm_add_le (-(x - y)) (GameTheory.planarSkew x - GameTheory.planarSkew y)
      rw [norm_neg] at htri
      linarith
  have hsol0 : IsMintyVIPSol X (meanOperator skewSplitSample) 0 := by
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun u hu ↦ ?_⟩
    rw [meanOperator_skewSplitSample]
    have hvi0 : GameTheory.IsVariationalInequalitySol X GameTheory.planarSkew 0 :=
      (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff 0).mpr rfl
    have hminty := (GameTheory.isVariationalInequalitySol_iff_minty hconv
      (GameTheory.isMonotoneOperatorOn_planarSkew X)
      GameTheory.lipschitzWith_one_planarSkew.continuous.continuousOn).mp hvi0
    have h0 := hminty.2 u hu
    rw [show (0 - u : EuclideanSpace ℝ (Fin 2)) = -(u - 0) by abel, inner_neg_right, neg_nonpos]
    exact h0
  have hnsol : ¬ IsMintyVIPSol X (meanOperator skewSplitSample) (EuclideanSpace.single 0 1) := by
    intro hsol
    have hvi : GameTheory.IsVariationalInequalitySol X (meanOperator skewSplitSample)
        (EuclideanSpace.single 0 1) :=
      (isMintyVIPSol_iff_isVariationalInequalitySol hconv hmono
        (hlip.isLipschitzOn_meanOperator.continuousOn)).mp hsol
    have hvi_skew : GameTheory.IsVariationalInequalitySol X GameTheory.planarSkew
        (EuclideanSpace.single 0 1) := by
      simpa only [GameTheory.isVariationalInequalitySol_iff, meanOperator_skewSplitSample] using hvi
    have heq := (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff
      (EuclideanSpace.single 0 1)).mp hvi_skew
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) heq
    simp at h0
  exact ⟨X, hne, hcomp, hconv, skewSplitSample, hmono, hlip, hsol0, hnsol,
    seg_first_key_bound hne hcomp hconv (EuclideanSpace.single 0 1)
      (skewSplitSample 0 (EuclideanSpace.single 0 1))
      (skewSplitSample 1 (GameTheory.hilbertProjection X hne hcomp hconv
        (EuclideanSpace.single 0 1 - (1 / 4 : ℝ) • skewSplitSample 0 (EuclideanSpace.single 0 1))))
      (1 / 4) (1 / 4) (Metric.mem_closedBall_self zero_le_one)⟩

end NonVacuity

end Papers.arxiv_2608_06182

end
