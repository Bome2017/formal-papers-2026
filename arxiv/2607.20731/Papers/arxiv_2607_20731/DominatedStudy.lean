module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Frommann, "Rule-Induced Behavior of
   Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making",
   arXiv:2607.20731, https://arxiv.org/abs/2607.20731v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20731.Defs
public import Papers.arxiv_2607_20731.TestProblems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Dominated-Reference Metrics and Ordered Behavior Classification

This module formalizes under standard Lean axioms the dominated-reference evaluation metrics,
ordered behavior-classification rule set, and representative metric verifications in the
two-dimensional dominated-reference study of Olaf Frommann, *Rule-Induced Behavior of Fuzzy Scalar
Objective Functions for Reliable Multi-Criteria Decision Making*, `arXiv:2607.20731`:

1. **Dominated-reference metrics**: `domTol`, `DominatesWithTol`, `refViolation`, `refImprovement`,
   `paretoTol`, `IsParetoRecovered`, `stagnationTol`, `IsRefStagnant`, `domEndpointIndicator`,
   `tieHigh`, and `tieLow`, with zero-tolerance Pareto-dominance equivalence, irreflexivity and
   asymmetry, `L¹` difference/sum identities, quantitative improvement of `(lam, 0)` over
   `refDesign lam` (`≥ 1 / 4` on `convexFront`), zero-tolerance Pareto-set equivalence, and mutual
   exclusion between Pareto recovery and reference stagnation (`r_P + r_S ≤ 1`).
2. **Ordered behavior classification and benchmark verification**: `IsHighTie`, `IsLowTie`,
   `IsNotPlateau`, `IsNearReference`, `DominatesReference`, `IsParetoRecoveredRate`,
   `HasNoViolation`, `HasNoImprovement`, and `classifyDominatedBehavior`, with exact cascade
   equivalences and verification of all representative C4 cases (`RSP`, `RL`, `WRI`, `PRI`) plus
   the convex C1-F1 global Pareto tradeoff (`GPT`) benchmark.

## Main declarations

- `Papers.arxiv_2607_20731.domTol`, `Papers.arxiv_2607_20731.DominatesWithTol`,
  `Papers.arxiv_2607_20731.refViolation`, `Papers.arxiv_2607_20731.refImprovement`,
  `Papers.arxiv_2607_20731.paretoTol`, `Papers.arxiv_2607_20731.IsParetoRecovered`,
  `Papers.arxiv_2607_20731.stagnationTol`, `Papers.arxiv_2607_20731.IsRefStagnant`,
  `Papers.arxiv_2607_20731.domEndpointIndicator`, `Papers.arxiv_2607_20731.tieHigh`,
  `Papers.arxiv_2607_20731.tieLow`,
  `Papers.arxiv_2607_20731.paretoRate_add_stagnationRate_le_one`.
- `Papers.arxiv_2607_20731.IsHighTie`, `Papers.arxiv_2607_20731.IsLowTie`,
  `Papers.arxiv_2607_20731.IsNotPlateau`, `Papers.arxiv_2607_20731.IsNearReference`,
  `Papers.arxiv_2607_20731.DominatesReference`, `Papers.arxiv_2607_20731.IsParetoRecoveredRate`,
  `Papers.arxiv_2607_20731.HasNoViolation`, `Papers.arxiv_2607_20731.HasNoImprovement`,
  `Papers.arxiv_2607_20731.classifyDominatedBehavior`.

## Source correspondence

Anchored to `manuscript.tex`:
- `\label{sec:dominated_reference_metrics}`, `\label{tab:dominated_class_rules}`:
  `domTol` through `classifyDominatedBehavior`.
- `\label{sec:results}` and
  `\label{sec:dominated_reference_results}` (lines 1268–1410):
  representative benchmark theorems `classifyDominatedBehavior_c4_f1_to_f3` through
  `classifyDominatedBehavior_convex_c1_f1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20731

/-! ### 1. Dominated-reference pointwise and aggregated metrics -/

/-- Numerical tolerance `10⁻¹²` for testing reference dominance. -/
noncomputable def domTol : ℝ := (10 : ℝ)⁻¹ ^ 12
/-- Definitional equality for `domTol`. -/
lemma domTol_def : domTol = (10 : ℝ)⁻¹ ^ 12 := rfl
/-- Strict positivity of `domTol`. -/
theorem domTol_pos : 0 < domTol := by rw [domTol_def]; positivity
/-- Nonnegativity of `domTol`. -/
theorem domTol_nonneg : 0 ≤ domTol := domTol_pos.le

/-- Tolerance-relaxed Pareto dominance of `cOpt` over a reference criterion vector `cStar`. -/
def DominatesWithTol (ε_dom : ℝ) (cOpt cStar : Fin 2 → ℝ) : Prop :=
  (∀ i, cOpt i ≤ cStar i + ε_dom) ∧ ∃ j, cOpt j < cStar j - ε_dom
/-- Definitional equality for `DominatesWithTol`. -/
lemma dominatesWithTol_def (ε_dom : ℝ) (cOpt cStar : Fin 2 → ℝ) :
    DominatesWithTol ε_dom cOpt cStar =
      ((∀ i, cOpt i ≤ cStar i + ε_dom) ∧ ∃ j, cOpt j < cStar j - ε_dom) := rfl
/-- Logical characterization of `DominatesWithTol`. -/
@[simp, grind =] lemma dominatesWithTol_iff {ε_dom : ℝ} {cOpt cStar : Fin 2 → ℝ} :
    DominatesWithTol ε_dom cOpt cStar ↔
      (∀ i, cOpt i ≤ cStar i + ε_dom) ∧ ∃ j, cOpt j < cStar j - ε_dom := Iff.rfl

/-- At zero tolerance `ε_dom = 0`, `DominatesWithTol 0 cOpt cStar` coincides with `cOpt < cStar`. -/
theorem dominatesWithTol_zero_iff {cOpt cStar : Fin 2 → ℝ} :
    DominatesWithTol 0 cOpt cStar ↔ cOpt < cStar := by
  rw [dominatesWithTol_iff, Pi.lt_def, Pi.le_def]; simp only [add_zero, sub_zero]

/-- For nonnegative tolerance `0 ≤ ε_dom`, `DominatesWithTol ε_dom` is irreflexive. -/
theorem DominatesWithTol.irrefl {ε_dom : ℝ} (hε : 0 ≤ ε_dom) (c : Fin 2 → ℝ) :
    ¬ DominatesWithTol ε_dom c c := by rintro ⟨_, j, hj⟩; linarith
/-- `DominatesWithTol ε_dom` is asymmetric for every tolerance `ε_dom : ℝ`. -/
theorem DominatesWithTol.asymm {ε_dom : ℝ} {cOpt cStar : Fin 2 → ℝ}
    (h : DominatesWithTol ε_dom cOpt cStar) : ¬ DominatesWithTol ε_dom cStar cOpt := by
  rintro ⟨hle, _⟩; rcases h with ⟨_, j, hj⟩; linarith [hle j]

/-- Coordinatewise improvement beyond `ε_dom` (`0 ≤ ε_dom`) yields strong and strict dominance. -/
theorem stronglyDominates_and_dominatesWithTol_of_lt_sub {ε_dom : ℝ} (hε : 0 ≤ ε_dom)
    {cOpt cStar : Fin 2 → ℝ} (h : ∀ i, cOpt i < cStar i - ε_dom) :
    Multiobjective.StronglyDominates cOpt cStar ∧
      DominatesWithTol ε_dom cOpt cStar ∧ cOpt < cStar :=
  ⟨Multiobjective.stronglyDominates_iff.mpr fun i ↦ by linarith [h i],
    ⟨fun i ↦ by linarith [h i], ⟨0, h 0⟩⟩,
    Pi.lt_def.mpr ⟨fun i ↦ by linarith [h i], ⟨0, by linarith [h 0]⟩⟩⟩

/-- Total criterion-wise reference violation `∑ i, max 0 (cOpt i - cStar i)`. -/
def refViolation (cOpt cStar : Fin 2 → ℝ) : ℝ :=
  max 0 (cOpt 0 - cStar 0) + max 0 (cOpt 1 - cStar 1)
/-- Definitional equality for `refViolation`. -/
lemma refViolation_def (cOpt cStar : Fin 2 → ℝ) :
    refViolation cOpt cStar = max 0 (cOpt 0 - cStar 0) + max 0 (cOpt 1 - cStar 1) := rfl
/-- Evaluation formula for `refViolation`. -/
@[simp, grind =] lemma refViolation_apply (cOpt cStar : Fin 2 → ℝ) :
    refViolation cOpt cStar = max 0 (cOpt 0 - cStar 0) + max 0 (cOpt 1 - cStar 1) := rfl

/-- Total criterion-wise reference improvement `∑ i, max 0 (cStar i - cOpt i)`. -/
def refImprovement (cOpt cStar : Fin 2 → ℝ) : ℝ :=
  max 0 (cStar 0 - cOpt 0) + max 0 (cStar 1 - cOpt 1)
/-- Definitional equality for `refImprovement`. -/
lemma refImprovement_def (cOpt cStar : Fin 2 → ℝ) :
    refImprovement cOpt cStar = max 0 (cStar 0 - cOpt 0) + max 0 (cStar 1 - cOpt 1) := rfl
/-- Evaluation formula for `refImprovement`. -/
@[simp, grind =] lemma refImprovement_apply (cOpt cStar : Fin 2 → ℝ) :
    refImprovement cOpt cStar = max 0 (cStar 0 - cOpt 0) + max 0 (cStar 1 - cOpt 1) := rfl
/-- Symmetry duality `refImprovement cOpt cStar = refViolation cStar cOpt`. -/
theorem refImprovement_eq_refViolation_swap (cOpt cStar : Fin 2 → ℝ) :
    refImprovement cOpt cStar = refViolation cStar cOpt := rfl

/-- `refViolation` is always nonnegative. -/
theorem refViolation_nonneg (cOpt cStar : Fin 2 → ℝ) : 0 ≤ refViolation cOpt cStar :=
  add_nonneg (le_max_left 0 _) (le_max_left 0 _)
/-- `refImprovement` is always nonnegative. -/
theorem refImprovement_nonneg (cOpt cStar : Fin 2 → ℝ) : 0 ≤ refImprovement cOpt cStar :=
  add_nonneg (le_max_left 0 _) (le_max_left 0 _)
/-- `refViolation` vanishes when `cOpt = cStar`. -/
theorem refViolation_self (c : Fin 2 → ℝ) : refViolation c c = 0 := by
  rw [refViolation_def, sub_self, sub_self, max_self, add_zero]
/-- `refImprovement` vanishes when `cOpt = cStar`. -/
theorem refImprovement_self (c : Fin 2 → ℝ) : refImprovement c c = 0 := by
  rw [refImprovement_def, sub_self, sub_self, max_self, add_zero]

/-- `refViolation cOpt cStar = 0` iff `cOpt ≤ cStar` coordinatewise. -/
theorem refViolation_eq_zero_iff {cOpt cStar : Fin 2 → ℝ} :
    refViolation cOpt cStar = 0 ↔ cOpt ≤ cStar := by
  rw [refViolation_def, Pi.le_def, Fin.forall_fin_two]
  have h0 : 0 ≤ max 0 (cOpt 0 - cStar 0) := le_max_left 0 _
  have h1 : 0 ≤ max 0 (cOpt 1 - cStar 1) := le_max_left 0 _
  refine ⟨fun h ↦ ?_, fun ⟨hc0, hc1⟩ ↦ ?_⟩
  · exact ⟨by linarith [le_max_right 0 (cOpt 0 - cStar 0)],
      by linarith [le_max_right 0 (cOpt 1 - cStar 1)]⟩
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]

/-- `refImprovement cOpt cStar = 0` iff `cStar ≤ cOpt` coordinatewise. -/
theorem refImprovement_eq_zero_iff {cOpt cStar : Fin 2 → ℝ} :
    refImprovement cOpt cStar = 0 ↔ cStar ≤ cOpt := refViolation_eq_zero_iff

private lemma max_sub_max_neg (d : ℝ) : max 0 (-d) - max 0 d = -d := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right hd, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hd, max_eq_right (by linarith)]; ring

private lemma max_add_max_neg (d : ℝ) : max 0 (-d) + max 0 d = |d| := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right hd, max_eq_left (by linarith), abs_of_nonneg hd]; ring
  · rw [max_eq_left hd, max_eq_right (by linarith), abs_of_nonpos hd]; ring

/-- Signed difference identity: `refImprovement - refViolation` equals total signed gain. -/
theorem refImprovement_sub_refViolation (cOpt cStar : Fin 2 → ℝ) :
    refImprovement cOpt cStar - refViolation cOpt cStar =
      (cStar 0 - cOpt 0) + (cStar 1 - cOpt 1) := by
  have h0 := max_sub_max_neg (cOpt 0 - cStar 0); have h1 := max_sub_max_neg (cOpt 1 - cStar 1)
  rw [show -(cOpt 0 - cStar 0) = cStar 0 - cOpt 0 by ring] at h0
  rw [show -(cOpt 1 - cStar 1) = cStar 1 - cOpt 1 by ring] at h1
  rw [refImprovement_def, refViolation_def]; linarith

/-- Unsigned sum identity: `refImprovement + refViolation` equals `L¹` criterion distance. -/
theorem refImprovement_add_refViolation (cOpt cStar : Fin 2 → ℝ) :
    refImprovement cOpt cStar + refViolation cOpt cStar =
      |cOpt 0 - cStar 0| + |cOpt 1 - cStar 1| := by
  have h0 := max_add_max_neg (cOpt 0 - cStar 0); have h1 := max_add_max_neg (cOpt 1 - cStar 1)
  rw [show -(cOpt 0 - cStar 0) = cStar 0 - cOpt 0 by ring] at h0
  rw [show -(cOpt 1 - cStar 1) = cStar 1 - cOpt 1 by ring] at h1
  rw [refImprovement_def, refViolation_def]; linarith

/-- `cOpt < cStar` holds iff `refViolation cOpt cStar = 0` and `0 < refImprovement cOpt cStar`. -/
theorem lt_iff_refViolation_eq_zero_and_refImprovement_pos {cOpt cStar : Fin 2 → ℝ} :
    cOpt < cStar ↔ refViolation cOpt cStar = 0 ∧ 0 < refImprovement cOpt cStar := by
  rw [Pi.lt_def, ← refViolation_eq_zero_iff]
  refine ⟨fun ⟨hv0, hex⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, himp⟩ ↦ ⟨hv0, ?_⟩⟩
  · rw [refImprovement_def]; rcases Fin.exists_fin_two.mp hex with h0 | h1
    · have hm : 0 < max 0 (cStar 0 - cOpt 0) := lt_max_of_lt_right (by linarith)
      linarith [le_max_left 0 (cStar 1 - cOpt 1)]
    · have hm : 0 < max 0 (cStar 1 - cOpt 1) := lt_max_of_lt_right (by linarith)
      linarith [le_max_left 0 (cStar 0 - cOpt 0)]
  · by_contra hnot; push Not at hnot
    linarith [refImprovement_eq_zero_iff.mpr (hnot : cStar ≤ cOpt)]

/-- Under `DominatesWithTol ε_dom cOpt cStar` (`0 ≤ ε_dom`), `refViolation ≤ 2 * ε_dom`. -/
theorem DominatesWithTol.refViolation_le {ε_dom : ℝ} (hε : 0 ≤ ε_dom)
    {cOpt cStar : Fin 2 → ℝ} (h : DominatesWithTol ε_dom cOpt cStar) :
    refViolation cOpt cStar ≤ 2 * ε_dom := by
  rw [refViolation_def]
  linarith [max_le hε (by linarith [h.1 0] : cOpt 0 - cStar 0 ≤ ε_dom),
    max_le hε (by linarith [h.1 1] : cOpt 1 - cStar 1 ≤ ε_dom)]

/-- Under `DominatesWithTol ε_dom cOpt cStar`, `ε_dom < refImprovement cOpt cStar`. -/
theorem DominatesWithTol.lt_refImprovement {ε_dom : ℝ}
    {cOpt cStar : Fin 2 → ℝ} (h : DominatesWithTol ε_dom cOpt cStar) :
    ε_dom < refImprovement cOpt cStar := by
  rcases h with ⟨_, hex⟩; rw [refImprovement_def]
  rcases Fin.exists_fin_two.mp hex with h0 | h1
  · have hm : ε_dom < max 0 (cStar 0 - cOpt 0) := lt_max_of_lt_right (by linarith)
    linarith [le_max_left 0 (cStar 1 - cOpt 1)]
  · have hm : ε_dom < max 0 (cStar 1 - cOpt 1) := lt_max_of_lt_right (by linarith)
    linarith [le_max_left 0 (cStar 0 - cOpt 0)]

/-- Under `DominatesWithTol ε_dom cOpt cStar` (`0 ≤ ε_dom`), `0 < refImprovement cOpt cStar`. -/
theorem DominatesWithTol.refImprovement_pos {ε_dom : ℝ} (hε : 0 ≤ ε_dom)
    {cOpt cStar : Fin 2 → ℝ} (h : DominatesWithTol ε_dom cOpt cStar) :
    0 < refImprovement cOpt cStar := lt_of_le_of_lt hε h.lt_refImprovement

/-- Zero reference violation of `(lam, 0)` relative to `refDesign lam` on `[0, 1]`. -/
theorem refViolation_pareto_refDesign {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    refViolation (embeddedCriteria g (lam, 0)) (embeddedCriteria g (refDesign lam)) = 0 := by
  have hglam := hg lam hlam; rw [refViolation_eq_zero_iff, Pi.le_def, Fin.forall_fin_two]
  simp only [embeddedCriteria_zero_coord, embeddedCriteria_one_coord, refDesign_fst,
    refDesign_snd, eta_eq]
  exact ⟨by linarith [hlam.2], by linarith [hglam.2]⟩

/-- Closed-form improvement `(1 / 4) * (2 - lam - g lam)` of `(lam, 0)` over `refDesign lam`. -/
theorem refImprovement_pareto_refDesign {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 1, g t ∈ Set.Icc 0 1) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    refImprovement (embeddedCriteria g (lam, 0)) (embeddedCriteria g (refDesign lam)) =
      (1 / 4) * (2 - lam - g lam) := by
  have hglam := hg lam hlam; rw [refImprovement_def]
  simp only [embeddedCriteria_zero_coord, embeddedCriteria_one_coord, refDesign_fst,
    refDesign_snd, eta_eq]
  rw [max_eq_right (by linarith [hlam.2]), max_eq_right (by linarith [hglam.2])]; ring

/-- Secant upper bound `convexFront lam ≤ 1 - lam` for all `lam ∈ [0, 1]`. -/
theorem convexFront_le_one_sub {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    convexFront lam ≤ 1 - lam := by
  have h1 : 0 < 1 + lam := by linarith [hlam.1]
  have hden : 0 < 3 * (1 + lam) ^ 2 := by positivity
  have hdiff : (1 - lam) - convexFront lam =
      lam * (1 - lam) * (5 + 3 * lam) / (3 * (1 + lam) ^ 2) := by
    rw [convexFront_apply]; field_simp [h1.ne']; ring
  linarith [hdiff ▸ div_nonneg
    (mul_nonneg (mul_nonneg hlam.1 (by linarith [hlam.2])) (by linarith [hlam.1])) hden.le]

/-- Uniform improvement lower bound `1 / 4 ≤ refImprovement` of `(lam, 0)` on `convexFront`. -/
theorem one_fourth_le_refImprovement_pareto_refDesign_convexFront
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    1 / 4 ≤ refImprovement (embeddedCriteria convexFront (lam, 0))
      (embeddedCriteria convexFront (refDesign lam)) := by
  rw [refImprovement_pareto_refDesign (fun _ ht ↦ convexFront_mem_Icc ht) hlam]
  linarith [convexFront_le_one_sub hlam]

/-- Design-space Pareto-recovery tolerance `0.005 = 1 / 200`. -/
noncomputable def paretoTol : ℝ := 1 / 200
/-- Definitional equality for `paretoTol`. -/
lemma paretoTol_def : paretoTol = 1 / 200 := rfl
/-- Strict positivity of `paretoTol`. -/
theorem paretoTol_pos : 0 < paretoTol := by rw [paretoTol_def]; norm_num

/-- Design-space Pareto-recovery predicate `zOpt.2 ≤ ε_P`. -/
def IsParetoRecovered (ε_P : ℝ) (zOpt : ℝ × ℝ) : Prop := zOpt.2 ≤ ε_P
/-- Definitional equality for `IsParetoRecovered`. -/
lemma isParetoRecovered_def (ε_P : ℝ) (zOpt : ℝ × ℝ) :
    IsParetoRecovered ε_P zOpt = (zOpt.2 ≤ ε_P) := rfl
/-- Logical characterization of `IsParetoRecovered`. -/
@[simp, grind =] lemma isParetoRecovered_iff {ε_P : ℝ} {zOpt : ℝ × ℝ} :
    IsParetoRecovered ε_P zOpt ↔ zOpt.2 ≤ ε_P := Iff.rfl

/-- At `ε_P = 0`, `IsParetoRecovered 0 zOpt` on `designSpace` characterizes `paretoSet`. -/
theorem isParetoRecovered_zero_iff_mem_paretoSet {g : ℝ → ℝ}
    (hanti : StrictAntiOn g (Set.Icc 0 1)) (h0 : g 0 = 1)
    {zOpt : ℝ × ℝ} (hz : zOpt ∈ designSpace) :
    IsParetoRecovered 0 zOpt ↔
      zOpt ∈ Multiobjective.paretoSet designSpace (embeddedCriteria g) := by
  rw [isParetoRecovered_iff, paretoSet_embeddedCriteria hanti h0, Set.mem_ofPred_eq,
    and_iff_right hz]
  exact ⟨fun hle ↦ le_antisymm hle hz.2.1, fun heq ↦ heq.le⟩

/-- Binary indicator (`1` or `0`) of `IsParetoRecovered ε_P zOpt`. -/
noncomputable def paretoIndicator (ε_P : ℝ) (zOpt : ℝ × ℝ) : ℝ :=
  let _ := Classical.propDecidable (IsParetoRecovered ε_P zOpt)
  if IsParetoRecovered ε_P zOpt then 1 else 0
/-- Definitional unfolding of `paretoIndicator`. -/
lemma paretoIndicator_def (ε_P : ℝ) (zOpt : ℝ × ℝ) :
    paretoIndicator ε_P zOpt =
      let _ := Classical.propDecidable (IsParetoRecovered ε_P zOpt)
      if IsParetoRecovered ε_P zOpt then 1 else 0 := rfl
/-- `paretoIndicator` equals `1` when `IsParetoRecovered ε_P zOpt` holds. -/
theorem paretoIndicator_eq_one {ε_P : ℝ} {zOpt : ℝ × ℝ} (h : IsParetoRecovered ε_P zOpt) :
    paretoIndicator ε_P zOpt = 1 := by
  classical rw [paretoIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- `paretoIndicator` equals `0` when `¬ IsParetoRecovered ε_P zOpt`. -/
theorem paretoIndicator_eq_zero {ε_P : ℝ} {zOpt : ℝ × ℝ} (h : ¬ IsParetoRecovered ε_P zOpt) :
    paretoIndicator ε_P zOpt = 0 := by
  classical rw [paretoIndicator_def]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Design-space reference-stagnation tolerance `0.005 = 1 / 200`. -/
noncomputable def stagnationTol : ℝ := 1 / 200
/-- Definitional equality for `stagnationTol`. -/
lemma stagnationTol_def : stagnationTol = 1 / 200 := rfl
/-- Strict positivity of `stagnationTol`. -/
theorem stagnationTol_pos : 0 < stagnationTol := by rw [stagnationTol_def]; norm_num

/-- Design-space reference-stagnation predicate `|zOpt.1 - zRef.1| ≤ ε_R ∧ |zOpt.2 - zRef.2| ≤ ε_R`.
-/
def IsRefStagnant (ε_R : ℝ) (zOpt zRef : ℝ × ℝ) : Prop :=
  |zOpt.1 - zRef.1| ≤ ε_R ∧ |zOpt.2 - zRef.2| ≤ ε_R
/-- Definitional equality for `IsRefStagnant`. -/
lemma isRefStagnant_def (ε_R : ℝ) (zOpt zRef : ℝ × ℝ) :
    IsRefStagnant ε_R zOpt zRef = (|zOpt.1 - zRef.1| ≤ ε_R ∧ |zOpt.2 - zRef.2| ≤ ε_R) := rfl
/-- Logical characterization of `IsRefStagnant`. -/
@[simp, grind =] lemma isRefStagnant_iff {ε_R : ℝ} {zOpt zRef : ℝ × ℝ} :
    IsRefStagnant ε_R zOpt zRef ↔ |zOpt.1 - zRef.1| ≤ ε_R ∧ |zOpt.2 - zRef.2| ≤ ε_R := Iff.rfl
/-- Reflexivity of `IsRefStagnant` for nonnegative `0 ≤ ε_R`. -/
theorem isRefStagnant_self {ε_R : ℝ} (hε : 0 ≤ ε_R) (z : ℝ × ℝ) :
    IsRefStagnant ε_R z z := by rw [isRefStagnant_iff, sub_self, sub_self, abs_zero]; exact ⟨hε, hε⟩

/-- Binary indicator (`1` or `0`) of `IsRefStagnant ε_R zOpt zRef`. -/
noncomputable def stagnationIndicator (ε_R : ℝ) (zOpt zRef : ℝ × ℝ) : ℝ :=
  let _ := Classical.propDecidable (IsRefStagnant ε_R zOpt zRef)
  if IsRefStagnant ε_R zOpt zRef then 1 else 0
/-- Definitional unfolding of `stagnationIndicator`. -/
lemma stagnationIndicator_def (ε_R : ℝ) (zOpt zRef : ℝ × ℝ) :
    stagnationIndicator ε_R zOpt zRef =
      let _ := Classical.propDecidable (IsRefStagnant ε_R zOpt zRef)
      if IsRefStagnant ε_R zOpt zRef then 1 else 0 := rfl
/-- `stagnationIndicator` equals `1` when `IsRefStagnant ε_R zOpt zRef` holds. -/
theorem stagnationIndicator_eq_one {ε_R : ℝ} {zOpt zRef : ℝ × ℝ}
    (h : IsRefStagnant ε_R zOpt zRef) : stagnationIndicator ε_R zOpt zRef = 1 := by
  classical rw [stagnationIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- `stagnationIndicator` equals `0` when `¬ IsRefStagnant ε_R zOpt zRef`. -/
theorem stagnationIndicator_eq_zero {ε_R : ℝ} {zOpt zRef : ℝ × ℝ}
    (h : ¬ IsRefStagnant ε_R zOpt zRef) : stagnationIndicator ε_R zOpt zRef = 0 := by
  classical rw [stagnationIndicator_def]; exact ite_eq_right_iff.mpr fun hs ↦ absurd hs h

/-- Binary indicator (`1` or `0`) of `DominatesWithTol ε_dom cOpt cStar`. -/
noncomputable def dominanceIndicator (ε_dom : ℝ) (cOpt cStar : Fin 2 → ℝ) : ℝ :=
  let _ := Classical.propDecidable (DominatesWithTol ε_dom cOpt cStar)
  if DominatesWithTol ε_dom cOpt cStar then 1 else 0
/-- Definitional unfolding of `dominanceIndicator`. -/
lemma dominanceIndicator_def (ε_dom : ℝ) (cOpt cStar : Fin 2 → ℝ) :
    dominanceIndicator ε_dom cOpt cStar =
      let _ := Classical.propDecidable (DominatesWithTol ε_dom cOpt cStar)
      if DominatesWithTol ε_dom cOpt cStar then 1 else 0 := rfl
/-- `dominanceIndicator` equals `1` when `DominatesWithTol ε_dom cOpt cStar` holds. -/
theorem dominanceIndicator_eq_one {ε_dom : ℝ} {cOpt cStar : Fin 2 → ℝ}
    (h : DominatesWithTol ε_dom cOpt cStar) : dominanceIndicator ε_dom cOpt cStar = 1 := by
  classical rw [dominanceIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- `dominanceIndicator` equals `0` when `¬ DominatesWithTol ε_dom cOpt cStar`. -/
theorem dominanceIndicator_eq_zero {ε_dom : ℝ} {cOpt cStar : Fin 2 → ℝ}
    (h : ¬ DominatesWithTol ε_dom cOpt cStar) : dominanceIndicator ε_dom cOpt cStar = 0 := by
  classical rw [dominanceIndicator_def]; exact ite_eq_right_iff.mpr fun hd ↦ absurd hd h

/-- Endpoint indicator (`1` if `zOpt.1 ≤ 1 / 20` or `19 / 20 ≤ zOpt.1`, else `0`). -/
noncomputable def domEndpointIndicator (zOpt : ℝ × ℝ) : ℝ :=
  if zOpt.1 ≤ 1 / 20 ∨ 19 / 20 ≤ zOpt.1 then 1 else 0
/-- Definitional unfolding of `domEndpointIndicator`. -/
lemma domEndpointIndicator_def (zOpt : ℝ × ℝ) :
    domEndpointIndicator zOpt = if zOpt.1 ≤ 1 / 20 ∨ 19 / 20 ≤ zOpt.1 then 1 else 0 := rfl
/-- `domEndpointIndicator` equals `1` near either endpoint. -/
theorem domEndpointIndicator_eq_one {zOpt : ℝ × ℝ}
    (h : zOpt.1 ≤ 1 / 20 ∨ 19 / 20 ≤ zOpt.1) : domEndpointIndicator zOpt = 1 := by
  rw [domEndpointIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- `domEndpointIndicator` equals `0` on the interior `(1 / 20, 19 / 20)`. -/
theorem domEndpointIndicator_eq_zero {zOpt : ℝ × ℝ}
    (h : zOpt.1 ∈ Set.Ioo (1 / 20) (19 / 20)) : domEndpointIndicator zOpt = 0 := by
  rw [domEndpointIndicator_def]; refine ite_eq_right_iff.mpr fun hc ↦ ?_
  rcases hc with hle | hge <;> linarith [h.1, h.2]
/-- `domEndpointIndicator` takes values in `[0, 1]`. -/
theorem domEndpointIndicator_mem_Icc (zOpt : ℝ × ℝ) :
    domEndpointIndicator zOpt ∈ Set.Icc 0 1 := by
  rw [domEndpointIndicator_def]; split_ifs <;> norm_num

/-- High tie-fraction threshold `τ_high = 1 / 2`. -/
noncomputable def tieHigh : ℝ := 1 / 2
/-- Definitional equality for `tieHigh`. -/
lemma tieHigh_def : tieHigh = 1 / 2 := rfl
/-- Low tie-fraction threshold `τ_low = 1 / 100`. -/
noncomputable def tieLow : ℝ := 1 / 100
/-- Definitional equality for `tieLow`. -/
lemma tieLow_def : tieLow = 1 / 100 := rfl
/-- Strict separation `tieLow < tieHigh` between low-tie and high-tie thresholds. -/
theorem tieLow_lt_tieHigh : tieLow < tieHigh := by rw [tieLow_def, tieHigh_def]; norm_num

/-- Mutual exclusion between `IsParetoRecovered` and `IsRefStagnant` when `ε_P + ε_R < zRef.2`. -/
theorem not_isParetoRecovered_and_isRefStagnant {ε_P ε_R : ℝ} {zOpt zRef : ℝ × ℝ}
    (hsep : ε_P + ε_R < zRef.2) :
    ¬ (IsParetoRecovered ε_P zOpt ∧ IsRefStagnant ε_R zOpt zRef) := by
  rintro ⟨hP, _, hS2⟩; rw [isParetoRecovered_iff] at hP; linarith [(abs_le.mp hS2).1]

/-- Specialization to `paretoTol`, `stagnationTol`, and `refDesign lam = (lam, 1 / 2)`. -/
theorem not_isParetoRecovered_and_isRefStagnant_refDesign (lam : ℝ) (zOpt : ℝ × ℝ) :
    ¬ (IsParetoRecovered paretoTol zOpt ∧ IsRefStagnant stagnationTol zOpt (refDesign lam)) :=
  not_isParetoRecovered_and_isRefStagnant
    (by rw [paretoTol_def, stagnationTol_def, refDesign_snd]; norm_num)

/-- Pointwise bound `paretoIndicator + stagnationIndicator ≤ 1` when `ε_P + ε_R < zRef.2`. -/
theorem paretoIndicator_add_stagnationIndicator_le_one {ε_P ε_R : ℝ} {zOpt zRef : ℝ × ℝ}
    (hsep : ε_P + ε_R < zRef.2) :
    paretoIndicator ε_P zOpt + stagnationIndicator ε_R zOpt zRef ≤ 1 := by
  have hexcl := not_isParetoRecovered_and_isRefStagnant (zOpt := zOpt) hsep
  by_cases hP : IsParetoRecovered ε_P zOpt
  · rw [paretoIndicator_eq_one hP, stagnationIndicator_eq_zero fun hS ↦ hexcl ⟨hP, hS⟩]; norm_num
  · rw [paretoIndicator_eq_zero hP]
    by_cases hS : IsRefStagnant ε_R zOpt zRef
    · rw [stagnationIndicator_eq_one hS]; norm_num
    · rw [stagnationIndicator_eq_zero hS]; norm_num

/-- Aggregated rate bound `paretoRate + stagnationRate ≤ 1` on any nonempty `Λ`. -/
theorem paretoRate_add_stagnationRate_le_one {α : Type*} {Λ : Finset α} (hΛ : Λ.Nonempty)
    {ε_P ε_R : ℝ} (zOpt zRef : α → ℝ × ℝ) (hsep : ∀ lam ∈ Λ, ε_P + ε_R < (zRef lam).2) :
    meanOver Λ (fun lam ↦ paretoIndicator ε_P (zOpt lam)) +
      meanOver Λ (fun lam ↦ stagnationIndicator ε_R (zOpt lam) (zRef lam)) ≤ 1 := by
  rw [meanOver_def, meanOver_def, ← add_div, ← Finset.sum_add_distrib, ← meanOver_def]
  exact meanOver_le_of_forall_le hΛ fun lam hlam ↦
    paretoIndicator_add_stagnationIndicator_le_one (hsep lam hlam)

/-! ### 2. Ordered dominated-reference behavior classification and benchmark verification -/

/-- High-tie condition `tieHigh ≤ m.meanTie` (`0.5 ≤ τ̄`). -/
def IsHighTie (m : DominatedMetrics) : Prop := tieHigh ≤ m.meanTie
/-- Definitional equality for `IsHighTie`. -/
lemma isHighTie_def (m : DominatedMetrics) : IsHighTie m = (tieHigh ≤ m.meanTie) := rfl
/-- Logical characterization of `IsHighTie`. -/
@[simp, grind =] lemma isHighTie_iff {m : DominatedMetrics} :
    IsHighTie m ↔ tieHigh ≤ m.meanTie := Iff.rfl

/-- Low-tie condition `m.meanTie ≤ tieLow` (`τ̄ ≤ 0.01`). -/
def IsLowTie (m : DominatedMetrics) : Prop := m.meanTie ≤ tieLow
/-- Definitional equality for `IsLowTie`. -/
lemma isLowTie_def (m : DominatedMetrics) : IsLowTie m = (m.meanTie ≤ tieLow) := rfl
/-- Logical characterization of `IsLowTie`. -/
@[simp, grind =] lemma isLowTie_iff {m : DominatedMetrics} :
    IsLowTie m ↔ m.meanTie ≤ tieLow := Iff.rfl

/-- Non-plateau condition `m.meanTie < tieHigh` (`τ̄ < 0.5`). -/
def IsNotPlateau (m : DominatedMetrics) : Prop := m.meanTie < tieHigh
/-- Definitional equality for `IsNotPlateau`. -/
lemma isNotPlateau_def (m : DominatedMetrics) : IsNotPlateau m = (m.meanTie < tieHigh) := rfl
/-- Logical characterization of `IsNotPlateau`. -/
@[simp, grind =] lemma isNotPlateau_iff {m : DominatedMetrics} :
    IsNotPlateau m ↔ m.meanTie < tieHigh := Iff.rfl
/-- `IsNotPlateau m` is the exact logical negation of `IsHighTie m`. -/
theorem isNotPlateau_iff_not_isHighTie {m : DominatedMetrics} :
    IsNotPlateau m ↔ ¬ IsHighTie m := by rw [isNotPlateau_iff, isHighTie_iff, not_le]
/-- Every low-tie metric vector satisfies `IsNotPlateau`. -/
theorem IsLowTie.isNotPlateau {m : DominatedMetrics} (h : IsLowTie m) : IsNotPlateau m :=
  lt_of_le_of_lt h tieLow_lt_tieHigh

/-- Near-reference condition `19 / 20 ≤ m.stagnationRate` (`r_S ≥ 0.95`). -/
def IsNearReference (m : DominatedMetrics) : Prop := 19 / 20 ≤ m.stagnationRate
/-- Definitional equality for `IsNearReference`. -/
lemma isNearReference_def (m : DominatedMetrics) :
    IsNearReference m = (19 / 20 ≤ m.stagnationRate) := rfl
/-- Logical characterization of `IsNearReference`. -/
@[simp, grind =] lemma isNearReference_iff {m : DominatedMetrics} :
    IsNearReference m ↔ 19 / 20 ≤ m.stagnationRate := Iff.rfl

/-- Reference-dominance condition `19 / 20 ≤ m.dominanceRate` (`r_D ≥ 0.95`). -/
def DominatesReference (m : DominatedMetrics) : Prop := 19 / 20 ≤ m.dominanceRate
/-- Definitional equality for `DominatesReference`. -/
lemma dominatesReference_def (m : DominatedMetrics) :
    DominatesReference m = (19 / 20 ≤ m.dominanceRate) := rfl
/-- Logical characterization of `DominatesReference`. -/
@[simp, grind =] lemma dominatesReference_iff {m : DominatedMetrics} :
    DominatesReference m ↔ 19 / 20 ≤ m.dominanceRate := Iff.rfl

/-- Pareto-recovered rate condition `19 / 20 ≤ m.paretoRate` (`r_P ≥ 0.95`). -/
def IsParetoRecoveredRate (m : DominatedMetrics) : Prop := 19 / 20 ≤ m.paretoRate
/-- Definitional equality for `IsParetoRecoveredRate`. -/
lemma isParetoRecoveredRate_def (m : DominatedMetrics) :
    IsParetoRecoveredRate m = (19 / 20 ≤ m.paretoRate) := rfl
/-- Logical characterization of `IsParetoRecoveredRate`. -/
@[simp, grind =] lemma isParetoRecoveredRate_iff {m : DominatedMetrics} :
    IsParetoRecoveredRate m ↔ 19 / 20 ≤ m.paretoRate := Iff.rfl

/-- No-violation condition `m.meanViolation ≤ 1 / 1000` (`V̄ ≤ 0.001`). -/
def HasNoViolation (m : DominatedMetrics) : Prop := m.meanViolation ≤ 1 / 1000
/-- Definitional equality for `HasNoViolation`. -/
lemma hasNoViolation_def (m : DominatedMetrics) :
    HasNoViolation m = (m.meanViolation ≤ 1 / 1000) := rfl
/-- Logical characterization of `HasNoViolation`. -/
@[simp, grind =] lemma hasNoViolation_iff {m : DominatedMetrics} :
    HasNoViolation m ↔ m.meanViolation ≤ 1 / 1000 := Iff.rfl

/-- No-improvement condition `m.meanImprovement ≤ 1 / 100` (`Ī ≤ 0.01`). -/
def HasNoImprovement (m : DominatedMetrics) : Prop := m.meanImprovement ≤ 1 / 100
/-- Definitional equality for `HasNoImprovement`. -/
lemma hasNoImprovement_def (m : DominatedMetrics) :
    HasNoImprovement m = (m.meanImprovement ≤ 1 / 100) := rfl
/-- Logical characterization of `HasNoImprovement`. -/
@[simp, grind =] lemma hasNoImprovement_iff {m : DominatedMetrics} :
    HasNoImprovement m ↔ m.meanImprovement ≤ 1 / 100 := Iff.rfl

/-- Mutual exclusion of `IsNearReference` and `IsParetoRecoveredRate` when `r_P + r_S ≤ 1`. -/
theorem not_isNearReference_and_isParetoRecoveredRate {m : DominatedMetrics}
    (hsum : m.paretoRate + m.stagnationRate ≤ 1) :
    ¬ (IsNearReference m ∧ IsParetoRecoveredRate m) := by
  rintro ⟨hS, hP⟩; rw [isNearReference_iff] at hS; rw [isParetoRecoveredRate_iff] at hP; linarith

/-- Ordered behavior-class assignment rule set for the two-dimensional dominated-reference study.
-/
noncomputable def classifyDominatedBehavior (m : DominatedMetrics) : DominatedBehaviorClass :=
  let _ := Classical.propDecidable
  if IsNearReference m ∧ HasNoImprovement m ∧ IsHighTie m then .rsp
  else if IsNearReference m ∧ HasNoImprovement m then .rl
  else if DominatesReference m ∧ HasNoViolation m ∧ IsParetoRecoveredRate m ∧ IsLowTie m then .pri
  else if DominatesReference m ∧ HasNoViolation m ∧ IsNotPlateau m then .wri
  else if IsParetoRecoveredRate m ∧ IsLowTie m then .gpt
  else if m.endpointRate > 9 / 10 then .ext
  else .mix
/-- Definitional unfolding of `classifyDominatedBehavior`. -/
lemma classifyDominatedBehavior_def (m : DominatedMetrics) :
    classifyDominatedBehavior m =
      let _ := Classical.propDecidable
      if IsNearReference m ∧ HasNoImprovement m ∧ IsHighTie m then .rsp
      else if IsNearReference m ∧ HasNoImprovement m then .rl
      else if DominatesReference m ∧ HasNoViolation m ∧ IsParetoRecoveredRate m ∧ IsLowTie m then
        .pri
      else if DominatesReference m ∧ HasNoViolation m ∧ IsNotPlateau m then .wri
      else if IsParetoRecoveredRate m ∧ IsLowTie m then .gpt
      else if m.endpointRate > 9 / 10 then .ext
      else .mix := rfl

/-- Cascade characterization of `.rsp` (reference-stagnation plateau). -/
theorem classifyDominatedBehavior_eq_rsp_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .rsp ↔
      IsNearReference m ∧ HasNoImprovement m ∧ IsHighTie m := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all

/-- Cascade characterization of `.rl` (reference lock). -/
theorem classifyDominatedBehavior_eq_rl_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .rl ↔
      IsNearReference m ∧ HasNoImprovement m ∧ IsNotPlateau m := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (nomatch h),
      fun ⟨_, _, hnp⟩ ↦ absurd h1.2.2 (isNotPlateau_iff_not_isHighTie.mp hnp)⟩
  · exact ⟨fun _ ↦ ⟨h2.1, h2.2,
      isNotPlateau_iff_not_isHighTie.mpr fun hht ↦ h1 ⟨h2.1, h2.2, hht⟩⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (nomatch h), fun ⟨hnr, hni, _⟩ ↦ absurd ⟨hnr, hni⟩ h2⟩

/-- Cascade characterization of `.pri` (Pareto reference improvement). -/
theorem classifyDominatedBehavior_eq_pri_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .pri ↔
      ¬ (IsNearReference m ∧ HasNoImprovement m) ∧
        DominatesReference m ∧ HasNoViolation m ∧ IsParetoRecoveredRate m ∧ IsLowTie m := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd ⟨h1.1, h1.2.1⟩ hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd h2 hn⟩
  · exact ⟨fun _ ↦ ⟨h2, h3⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (nomatch h), fun ⟨_, hd⟩ ↦ absurd hd h3⟩

/-- Simplified `.pri` characterization when `m.paretoRate + m.stagnationRate ≤ 1`. -/
theorem classifyDominatedBehavior_eq_pri_iff_of_rate_sum_le_one {m : DominatedMetrics}
    (hsum : m.paretoRate + m.stagnationRate ≤ 1) :
    classifyDominatedBehavior m = .pri ↔
      DominatesReference m ∧ HasNoViolation m ∧ IsParetoRecoveredRate m ∧ IsLowTie m := by
  rw [classifyDominatedBehavior_eq_pri_iff, and_iff_right_iff_imp]
  exact fun ⟨_, _, hP, _⟩ ⟨hS, _⟩ ↦ not_isNearReference_and_isParetoRecoveredRate hsum ⟨hS, hP⟩

/-- Cascade characterization of `.wri` (weak reference improvement). -/
theorem classifyDominatedBehavior_eq_wri_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .wri ↔
      ¬ (IsNearReference m ∧ HasNoImprovement m) ∧
        DominatesReference m ∧ HasNoViolation m ∧ IsNotPlateau m ∧
        ¬ (IsParetoRecoveredRate m ∧ IsLowTie m) := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd ⟨h1.1, h1.2.1⟩ hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd h2 hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, _, _, hn⟩ ↦ absurd ⟨h3.2.2.1, h3.2.2.2⟩ hn⟩
  · exact ⟨fun _ ↦ ⟨h2, h4.1, h4.2.1, h4.2.2, fun ⟨hp, hl⟩ ↦ h3 ⟨h4.1, h4.2.1, hp, hl⟩⟩,
      fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (nomatch h), fun ⟨_, hd, hnv, hnp, _⟩ ↦ absurd ⟨hd, hnv, hnp⟩ h4⟩

/-- Cascade characterization of `.gpt` (global Pareto tradeoff). -/
theorem classifyDominatedBehavior_eq_gpt_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .gpt ↔
      ¬ (IsNearReference m ∧ HasNoImprovement m) ∧
        ¬ (DominatesReference m ∧ HasNoViolation m) ∧
        IsParetoRecoveredRate m ∧ IsLowTie m := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd ⟨h1.1, h1.2.1⟩ hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd h2 hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, hnd, _⟩ ↦ absurd ⟨h3.1, h3.2.1⟩ hnd⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, hnd, _⟩ ↦ absurd ⟨h4.1, h4.2.1⟩ hnd⟩
  · exact ⟨fun _ ↦ ⟨h2, fun ⟨hd, hnv⟩ ↦ h4 ⟨hd, hnv, h5.2.isNotPlateau⟩, h5.1, h5.2⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, hp, hl⟩ ↦ absurd ⟨hp, hl⟩ h5⟩

/-- Cascade characterization of `.ext` (endpoint or extreme tradeoff). -/
theorem classifyDominatedBehavior_eq_ext_iff {m : DominatedMetrics} :
    classifyDominatedBehavior m = .ext ↔
      ¬ (IsNearReference m ∧ HasNoImprovement m) ∧
        ¬ (DominatesReference m ∧ HasNoViolation m ∧ IsNotPlateau m) ∧
        ¬ (IsParetoRecoveredRate m ∧ IsLowTie m) ∧ m.endpointRate > 9 / 10 := by
  rw [classifyDominatedBehavior_def]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd ⟨h1.1, h1.2.1⟩ hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨hn, _⟩ ↦ absurd h2 hn⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, hnp, _⟩ ↦ absurd ⟨h3.2.2.1, h3.2.2.2⟩ hnp⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, hnd, _⟩ ↦ absurd h4 hnd⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, hnp, _⟩ ↦ absurd h5 hnp⟩
  · exact ⟨fun _ ↦ ⟨h2, h4, h5, h6⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, _, _, he⟩ ↦ absurd he h6⟩


/-- Representative C4 single-consequent summary (convex and concave F1–F3) classifies as `.rsp`. -/
theorem classifyDominatedBehavior_c4_f1_to_f3 {vBar iBar rE : ℝ}
    (hv : vBar ≤ 75 / 100000) (hi : iBar ≤ 75 / 100000) :
    let m : DominatedMetrics :=
      { meanTie := 1, paretoRate := 0, stagnationRate := 1,
        dominanceRate := 0, endpointRate := rE, meanViolation := vBar, meanImprovement := iBar }
    HasNoViolation m ∧ classifyDominatedBehavior m = .rsp := by
  dsimp only; rw [hasNoViolation_iff, classifyDominatedBehavior_eq_rsp_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, isHighTie_iff, tieHigh_def]
  exact ⟨by linarith, by norm_num, by linarith, by norm_num⟩

/-- Representative convex C4-F4 summary (`τ̄ = 9.64 × 10⁻²`) classifies as `.rl`. -/
theorem classifyDominatedBehavior_convex_c4_f4 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 964 / 10000, paretoRate := 0, stagnationRate := 1,
        dominanceRate := 0, endpointRate := rE,
        meanViolation := 0, meanImprovement := 0 } = .rl := by
  rw [classifyDominatedBehavior_eq_rl_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, isNotPlateau_iff, tieHigh_def]; norm_num

/-- Representative concave C4-F4 summary (`τ̄ = 6.02 × 10⁻²`) classifies as `.rl`. -/
theorem classifyDominatedBehavior_concave_c4_f4 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 602 / 10000, paretoRate := 0, stagnationRate := 1,
        dominanceRate := 0, endpointRate := rE,
        meanViolation := 0, meanImprovement := 0 } = .rl := by
  rw [classifyDominatedBehavior_eq_rl_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, isNotPlateau_iff, tieHigh_def]; norm_num

/-- Representative convex C4-F5 summary (`Ī = 3.04 × 10⁻³`) classifies as `.wri`. -/
theorem classifyDominatedBehavior_convex_c4_f5 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 964 / 10000, paretoRate := 0, stagnationRate := 0,
        dominanceRate := 1, endpointRate := rE, meanViolation := 0,
        meanImprovement := 304 / 100000 } = .wri := by
  rw [classifyDominatedBehavior_eq_wri_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, dominatesReference_iff, hasNoViolation_iff,
    isNotPlateau_iff, isParetoRecoveredRate_iff, isLowTie_iff, tieHigh_def, tieLow_def]; norm_num

/-- Representative concave C4-F5 summary (`Ī = 2.05 × 10⁻³`) classifies as `.wri`. -/
theorem classifyDominatedBehavior_concave_c4_f5 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 602 / 10000, paretoRate := 0, stagnationRate := 0,
        dominanceRate := 1, endpointRate := rE, meanViolation := 0,
        meanImprovement := 205 / 100000 } = .wri := by
  rw [classifyDominatedBehavior_eq_wri_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, dominatesReference_iff, hasNoViolation_iff,
    isNotPlateau_iff, isParetoRecoveredRate_iff, isLowTie_iff, tieHigh_def, tieLow_def]; norm_num

/-- Representative convex C4-F6 summary (`Ī = 0.356, τ̄ = 4.97 × 10⁻⁶`) classifies as `.pri`. -/
theorem classifyDominatedBehavior_convex_c4_f6 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 497 / 100000000, paretoRate := 1, stagnationRate := 0,
        dominanceRate := 1, endpointRate := rE, meanViolation := 0,
        meanImprovement := 356 / 1000 } = .pri := by
  rw [classifyDominatedBehavior_eq_pri_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, dominatesReference_iff, hasNoViolation_iff,
    isParetoRecoveredRate_iff, isLowTie_iff, tieLow_def]; norm_num

/-- Representative concave C4-F6 summary (`Ī = 0.205, τ̄ = 4.97 × 10⁻⁶`) classifies as `.pri`. -/
theorem classifyDominatedBehavior_concave_c4_f6 (rE : ℝ) :
    classifyDominatedBehavior
      { meanTie := 497 / 100000000, paretoRate := 1, stagnationRate := 0,
        dominanceRate := 1, endpointRate := rE, meanViolation := 0,
        meanImprovement := 205 / 1000 } = .pri := by
  rw [classifyDominatedBehavior_eq_pri_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, dominatesReference_iff, hasNoViolation_iff,
    isParetoRecoveredRate_iff, isLowTie_iff, tieLow_def]; norm_num

/-- Convex C1-F1 global Pareto tradeoff benchmark (`r_P = 1, r_D = 0.475, V̄ = 0.0342`) is `.gpt`.
-/
theorem classifyDominatedBehavior_convex_c1_f1 {tau iBar rE : ℝ} (htau : tau ≤ tieLow) :
    classifyDominatedBehavior
      { meanTie := tau, paretoRate := 1, stagnationRate := 0,
        dominanceRate := 475 / 1000, endpointRate := rE, meanViolation := 342 / 10000,
        meanImprovement := iBar } = .gpt := by
  rw [classifyDominatedBehavior_eq_gpt_iff]
  simp only [isNearReference_iff, hasNoImprovement_iff, dominatesReference_iff, hasNoViolation_iff,
    isParetoRecoveredRate_iff, isLowTie_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, htau⟩

end Papers.arxiv_2607_20731
