module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2602_15079.Definitions

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Accuracy-Robustness Trade-offs, Biased Classifiers, and Pushforward Duality

Exact trade-off identities relating classification accuracy $A$, corrupted-instance robustness
accuracy $\tilde{A}$, and prediction-change robustness $A^*$ for unbiased and single-class biased
classifiers, pushforward measure reformulations for distribution-shift duality, and concrete
finite-space counterexamples and joint inhabitation constructions, proved under standard Lean
axioms.

## Source correspondence (`arXiv:2602.15079v1`)

- **Distributional hypotheses & unconditional binary identity** (`main.tex` L355--380,
  L1077--1092): `IsUniformClassDist`, `IsSingleClassBiasedDist`, `IsCondIndepGivenPred`,
  `isCondIndepGivenPred_comp_left`, `ciRobustAccuracy_eq_binary_decomp`,
  `ciRobustAccuracy_eq_binary_tradeoff_iff`.
- **Unbiased classifier trade-off, corollaries & finite-sampling depolarization bound**
  (`\label{theorem1}`, L357--372; Appendix A `\label{app:A}`, L1062--1110):
  `ciRobustAccuracy_eq_of_unbiased_binary`, `ciRobustAccuracy_eq_of_unbiased_binary_symm`,
  `ciRobustAccuracy_eq_of_unbiased_multiclass`,
  `unbiased_multiclass_rhs_eq_binary_of_card_two`, `binary_tradeoff_symm`,
  `abs_ciRobustAccuracy_sub_accuracy_eq`, `binary_tradeoff_strictAnti_accuracy`,
  `binary_tradeoff_strictAnti_pcRobustness`, `ciRobustAccuracy_eq_accuracy_of_pcRobustness_eq_one`,
  `ciRobustAccuracy_gt_depolarization_lower_bound`,
  `tendsto_depolarization_lower_bound_atTop`.
- **Single-class biased classifier trade-off** (`\label{theorem2}`,
  L375--384; Appendix B `\label{app:B}`, L1111--1131):
  `sum_condProb_eq_of_singleClassBiased`, `ciRobustAccuracy_eq_of_singleClassBiased_binary`,
  `singleClassBiased_rhs_eq_unbiased_of_eq_one_div`.
- **No-free-lunch pushforward measure duality** (Section 3.1.3, L670--692, Eqs. 678, 684, 688):
  `perturbedSampleMap`, `ciRobustLoss_eq_pushforward_globalLoss`,
  `ciRobustAccuracy_eq_pushforward_accuracy`, `pushforward_accuracy_eq_of_unbiased_binary`,
  `ciRobustAccuracy_eq_one_sub_accuracy_of_pcRobustness_eq_zero`,
  `pushforward_accuracy_eq_one_sub_of_pcRobustness_eq_zero`.
- **Counterexamples & joint non-degenerate realization**:
  `exists_counterexample_unbiased_binary_without_condIndep`,
  `exists_counterexample_unbiased_multiclass_card_three`,
  `exists_counterexample_unbiased_multiclass_without_sym`,
  `exists_counterexample_depolarization_subhalf_accuracy`,
  `exists_counterexample_biased_literal_sign`,
  `exists_counterexample_biased_binary_without_condIndep`,
  `exists_counterexample_singleClassBiased_card_three`,
  `exists_nondegenerate_joint_binary_tradeoffs`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. `\label{theorem1}` (`main.tex` L357--363, Appendix A L1080, L1107): the derivation implicitly
   uses conditional independence $\tilde{h} \perp c \mid h$, for $K \ge 3$ requires symmetric
   off-diagonal confusion and replaces $P(h = k \mid c = j)$ ($k \neq j$) by $1 - A$ rather than
   $(1 - A) / (K - 1)$ (`exists_counterexample_unbiased_binary_without_condIndep`,
   `exists_counterexample_unbiased_multiclass_card_three`,
   `exists_counterexample_unbiased_multiclass_without_sym`), and in Eq. (1107) requires $A > 1/2$
   so $(2A - 1) > 0$ preserves inequality direction
   (`exists_counterexample_depolarization_subhalf_accuracy`).
2. `\label{theorem2}` (`main.tex` L375--381, Appendix B L1114, L1129): requires conditional
   independence $\tilde{h} \perp c \mid h$
   (`exists_counterexample_biased_binary_without_condIndep`), substitutes into Appendix A's
   binary-only identity so both literal and sign-repaired Eq. `\eqref{eq:lemma2}` fail for
   $K \ge 3, \alpha \neq 1/K$ (`exists_counterexample_singleClassBiased_card_three`), and for
   $K = 2$ writes $(1 - 2A)$ in place of $(2A - 1)$ (`exists_counterexample_biased_literal_sign`).
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2602_15079

/-! ### 1. Distributional Predicates and Unconditional Binary Decomposition -/

section PredicatesAndBinaryDecomp

variable {Ω C : Type*} [MeasurableSpace Ω]

/-- Uniform marginal class distribution $P(f = j) = 1 / |C|$ across all labels $j \in C$. -/
def IsUniformClassDist [Fintype C] (P : Measure Ω) (f : Ω → C) : Prop :=
  ∀ j : C, P.real {ω | f ω = j} = 1 / (Fintype.card C : ℝ)

@[simp, grind =]
lemma isUniformClassDist_iff [Fintype C] {P : Measure Ω} {f : Ω → C} :
    IsUniformClassDist P f ↔ ∀ j : C, P.real {ω | f ω = j} = 1 / (Fintype.card C : ℝ) := by
  rfl

/-- Single-class biased marginal distribution with $P(h = a) = \alpha$ on distinguished class
$a \in C$ and uniform weight $(1 - \alpha) / (|C| - 1)$ on all remaining classes $i \neq a$. -/
def IsSingleClassBiasedDist [Fintype C] (P : Measure Ω) (h : Ω → C) (a : C) (α : ℝ) : Prop :=
  P.real {ω | h ω = a} = α ∧
    ∀ i : C, i ≠ a → P.real {ω | h ω = i} = (1 - α) / ((Fintype.card C : ℝ) - 1)

@[simp, grind =]
lemma isSingleClassBiasedDist_iff [Fintype C] {P : Measure Ω} {h : Ω → C} {a : C} {α : ℝ} :
    IsSingleClassBiasedDist P h a α ↔
      P.real {ω | h ω = a} = α ∧
        ∀ i : C, i ≠ a → P.real {ω | h ω = i} = (1 - α) / ((Fintype.card C : ℝ) - 1) := by
  rfl

/-- Conditional independence $\tilde{h} \perp c \mid h$ of perturbed predictions and ground-truth
labels given unperturbed predictions, expressed in multiplicative form
$P(\tilde{h} = i, h = k, c = j)\, P(h = k) = P(\tilde{h} = i, h = k)\, P(h = k, c = j)$. -/
def IsCondIndepGivenPred (P : Measure Ω) (hPert h c : Ω → C) : Prop :=
  ∀ i k j : C,
    P.real {ω | hPert ω = i ∧ h ω = k ∧ c ω = j} * P.real {ω | h ω = k} =
      P.real {ω | hPert ω = i ∧ h ω = k} * P.real {ω | h ω = k ∧ c ω = j}

@[simp, grind =]
lemma isCondIndepGivenPred_iff {P : Measure Ω} {hPert h c : Ω → C} :
    IsCondIndepGivenPred P hPert h c ↔
      ∀ i k j : C,
        P.real {ω | hPert ω = i ∧ h ω = k ∧ c ω = j} * P.real {ω | h ω = k} =
          P.real {ω | hPert ω = i ∧ h ω = k} * P.real {ω | h ω = k ∧ c ω = j} := by
  rfl

/-- Any deterministic post-processing $g \circ h$ of the unperturbed prediction $h$ is
conditionally independent of the ground-truth label $c$ given $h$. -/
lemma isCondIndepGivenPred_comp_left (P : Measure Ω) (g : C → C) (h c : Ω → C) :
    IsCondIndepGivenPred P (g ∘ h) h c := by
  rw [isCondIndepGivenPred_iff]
  intro i k j
  by_cases hgk : g k = i
  · have h1 : {ω | (g ∘ h) ω = i ∧ h ω = k ∧ c ω = j} = {ω | h ω = k ∧ c ω = j} := by
      ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨_, hk, hj⟩ ↦ ⟨hk, hj⟩, fun ⟨hk, hj⟩ ↦ ⟨hk ▸ hgk, hk, hj⟩⟩
    have h2 : {ω | (g ∘ h) ω = i ∧ h ω = k} = {ω | h ω = k} := by
      ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hk ▸ hgk, hk⟩⟩
    rw [h1, h2, mul_comm]
  · have h1 : {ω | (g ∘ h) ω = i ∧ h ω = k ∧ c ω = j} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hi, hk, _⟩; exact hgk (hk ▸ hi)
    have h2 : {ω | (g ∘ h) ω = i ∧ h ω = k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hi, hk⟩; exact hgk (hk ▸ hi)
    rw [h1, h2]
    simp

private lemma measurableSet_eq_const [MeasurableSpace C] [MeasurableSingletonClass C]
    {f : Ω → C} (hf : Measurable f) (j : C) : MeasurableSet {ω | f ω = j} :=
  hf (measurableSet_singleton j)

private lemma measurableSet_eq_and_eq [MeasurableSpace C] [MeasurableSingletonClass C]
    {f g : Ω → C} (hf : Measurable f) (hg : Measurable g) (i j : C) :
    MeasurableSet {ω | f ω = i ∧ g ω = j} :=
  (measurableSet_eq_const hf i).inter (measurableSet_eq_const hg j)

private lemma measurableSet_eq_fun [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {f g : Ω → C} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω = g ω} := by
  cases nonempty_fintype C
  have heq : {ω | f ω = g ω} = ⋃ j : C, ({ω | f ω = j} ∩ {ω | g ω = j}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨g ω, h, rfl⟩, fun ⟨_, hj1, hj2⟩ ↦ hj1.trans hj2.symm⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    (measurableSet_eq_const hf j).inter (measurableSet_eq_const hg j)

private lemma measureReal_eq_sum_fiber {P : Measure Ω} [IsProbabilityMeasure P] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → C} (hf : Measurable f) :
    P.real S = ∑ j : C, P.real (S ∩ {ω | f ω = j}) := by
  have hcov : S = ⋃ j ∈ (Finset.univ : Finset C), (S ∩ {ω | f ω = j}) := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset C))
      (fun j : C ↦ S ∩ {ω | f ω = j}) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun ω hωi hωj ↦ hij ?_
    exact hωi.2.symm.trans hωj.2
  calc P.real S = P.real (⋃ j ∈ (Finset.univ : Finset C), (S ∩ {ω | f ω = j})) := by rw [← hcov]
    _ = ∑ j : C, P.real (S ∩ {ω | f ω = j}) :=
      measureReal_biUnion_finset hdisj
        (fun j _ ↦ hS.inter (measurableSet_eq_const hf j))
        (fun j _ ↦ measure_ne_top P _)

private lemma measureReal_eq_fun_eq_sum {P : Measure Ω} [IsProbabilityMeasure P] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {f g : Ω → C} (hf : Measurable f) (hg : Measurable g) :
    P.real {ω | f ω = g ω} = ∑ j : C, P.real {ω | f ω = j ∧ g ω = j} := by
  rw [measureReal_eq_sum_fiber (measurableSet_eq_fun hf hg) hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hfg, hgj⟩ ↦ ⟨hfg.trans hgj, hgj⟩, fun ⟨hfj, hgj⟩ ↦ ⟨hfj.trans hgj.symm, hgj⟩⟩

private lemma exists_pair_of_card_eq_two [Fintype C] (hcard : Fintype.card C = 2) :
    ∃ x y : C, x ≠ y ∧ (∀ z : C, z = x ∨ z = y) ∧ ∀ f : C → ℝ, ∑ z : C, f z = f x + f y := by
  classical
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hcard)
  refine ⟨x, y, hxy, fun z ↦ ?_, fun f ↦ ?_⟩
  · have hz : z ∈ ({x, y} : Finset C) := huniv ▸ Finset.mem_univ z
    simpa using hz
  · rw [huniv, Finset.sum_pair hxy]

private lemma eq_of_ne_of_ne_of_card_two [Fintype C] (hcard : Fintype.card C = 2)
    {x y z : C} (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  obtain ⟨a, b, _, huniv, _⟩ := exists_pair_of_card_eq_two hcard
  rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl <;>
    rcases huniv z with rfl | rfl <;> simp_all

/-- Unconditional binary probability decomposition: for any binary label space ($|C| = 2$) and
measurable maps $\tilde{h}, h, c : \Omega \to C$,
$\tilde{A} = 1 - A - A^* + 2 P(\tilde{h} = h \wedge h = c)$ holds without any unbiasedness or
conditional independence assumptions. -/
theorem ciRobustAccuracy_eq_binary_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c) :
    ciRobustAccuracy P hPert c =
      1 - accuracy P h c - pcRobustness P hPert h +
        2 * P.real {ω | hPert ω = h ω ∧ h ω = c ω} := by
  rw [ciRobustAccuracy_def, accuracy_def, pcRobustness_def]
  set E1 : Set Ω := {ω | hPert ω = h ω}
  set E2 : Set Ω := {ω | h ω = c ω}
  have hE1 : MeasurableSet E1 := measurableSet_eq_fun hhPert hh
  have hE2 : MeasurableSet E2 := measurableSet_eq_fun hh hc
  have h11_10 : P.real E1 = P.real (E1 ∩ E2) + P.real (E1 ∩ E2ᶜ) := by
    have hunion : (E1 ∩ E2) ∪ (E1 ∩ E2ᶜ) = E1 := by
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    calc P.real E1 = P.real ((E1 ∩ E2) ∪ (E1 ∩ E2ᶜ)) := by rw [hunion]
      _ = P.real (E1 ∩ E2) + P.real (E1 ∩ E2ᶜ) :=
        measureReal_union (disjoint_compl_right.mono inf_le_right inf_le_right)
          (hE1.inter hE2.compl) (measure_ne_top P _) (measure_ne_top P _)
  have h01_00 : P.real E1ᶜ = P.real (E1ᶜ ∩ E2) + P.real (E1ᶜ ∩ E2ᶜ) := by
    have hunion : (E1ᶜ ∩ E2) ∪ (E1ᶜ ∩ E2ᶜ) = E1ᶜ := by
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    calc P.real E1ᶜ = P.real ((E1ᶜ ∩ E2) ∪ (E1ᶜ ∩ E2ᶜ)) := by rw [hunion]
      _ = P.real (E1ᶜ ∩ E2) + P.real (E1ᶜ ∩ E2ᶜ) :=
        measureReal_union (disjoint_compl_right.mono inf_le_right inf_le_right)
          (hE1.compl.inter hE2.compl) (measure_ne_top P _) (measure_ne_top P _)
  have htot : P.real E1 + P.real E1ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE1, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hacc : P.real E2 = P.real (E1 ∩ E2) + P.real (E1ᶜ ∩ E2) := by
    have hunion : (E1 ∩ E2) ∪ (E1ᶜ ∩ E2) = E2 := by
      rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
    calc P.real E2 = P.real ((E1 ∩ E2) ∪ (E1ᶜ ∩ E2)) := by rw [hunion]
      _ = P.real (E1 ∩ E2) + P.real (E1ᶜ ∩ E2) :=
        measureReal_union (disjoint_compl_right.mono inf_le_left inf_le_left)
          (hE1.compl.inter hE2) (measure_ne_top P _) (measure_ne_top P _)
  have hci_set : {ω | hPert ω = c ω} = (E1 ∩ E2) ∪ (E1ᶜ ∩ E2ᶜ) := by
    ext ω
    simp only [E1, E2, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro hpc
      by_cases hph : hPert ω = h ω
      · exact Or.inl ⟨hph, hph.symm.trans hpc⟩
      · exact Or.inr ⟨hph, fun hhc ↦ hph (hpc.trans hhc.symm)⟩
    · rintro (⟨hph, hhc⟩ | ⟨hph, hhc⟩)
      · exact hph.trans hhc
      · exact eq_of_ne_of_ne_of_card_two hcard hph (Ne.symm hhc)
  have hci : P.real {ω | hPert ω = c ω} = P.real (E1 ∩ E2) + P.real (E1ᶜ ∩ E2ᶜ) := by
    rw [hci_set, measureReal_union (disjoint_compl_right.mono inf_le_left inf_le_left)
      (hE1.compl.inter hE2.compl) (measure_ne_top P _) (measure_ne_top P _)]
  have hinter : E1 ∩ E2 = {ω | hPert ω = h ω ∧ h ω = c ω} := rfl
  rw [← hinter]
  linarith

/-- On a binary label space ($|C| = 2$), the bilinear accuracy-robustness relation
$\tilde{A} = A(2A^* - 1) + (1 - A^*)$ holds if and only if the agreement events
$\{\tilde{h} = h\}$ and $\{h = c\}$ factorize as
$P(\tilde{h} = h \wedge h = c) = A \cdot A^*$. -/
theorem ciRobustAccuracy_eq_binary_tradeoff_iff {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c) :
    ciRobustAccuracy P hPert c =
        accuracy P h c * (2 * pcRobustness P hPert h - 1) + (1 - pcRobustness P hPert h) ↔
      P.real {ω | hPert ω = h ω ∧ h ω = c ω} = accuracy P h c * pcRobustness P hPert h := by
  rw [ciRobustAccuracy_eq_binary_decomp hcard hhPert hh hc]
  constructor <;> intro hEq <;> linarith

end PredicatesAndBinaryDecomp

/-! ### 2. Unbiased Classifier Trade-offs, Corollaries, and Counterexamples -/

section UnbiasedClassifier

variable {Ω C : Type*} [MeasurableSpace Ω]

/-- General $K$-class unbiased accuracy-robustness identity: for $|C| \ge 2$, uniform ground-truth
and prediction marginals, conditional independence $\tilde{h} \perp c \mid h$, and symmetric
off-diagonal confusion $P(h = k \wedge c = j) = (1 - A) / (|C|(|C| - 1))$ for $k \neq j$, one has
$\tilde{A} = (|C| A A^* - A - A^* + 1) / (|C| - 1)$. -/
theorem ciRobustAccuracy_eq_of_unbiased_multiclass {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : 2 ≤ Fintype.card C) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h)
    (hci : IsCondIndepGivenPred P hPert h c)
    (hsym : ∀ j k : C, k ≠ j → P.real {ω | h ω = k ∧ c ω = j} =
      (1 - accuracy P h c) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))) :
    ciRobustAccuracy P hPert c =
      ((Fintype.card C : ℝ) * accuracy P h c * pcRobustness P hPert h -
        accuracy P h c - pcRobustness P hPert h + 1) /
        ((Fintype.card C : ℝ) - 1) := by
  classical
  have hK2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hK_ne : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have hKm1_ne : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have hdiag_hc : ∀ j : C,
      P.real {ω | h ω = j ∧ c ω = j} = accuracy P h c / (Fintype.card C : ℝ) := by
    intro j
    have hcj : P.real {ω | c ω = j} = ∑ k : C, P.real {ω | h ω = k ∧ c ω = j} := by
      rw [measureReal_eq_sum_fiber (measurableSet_eq_const hc j) hh]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ext ω; simp [and_comm]
    rw [hunif_c j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hcj
    have herase : ∑ k ∈ Finset.univ.erase j, P.real {ω | h ω = k ∧ c ω = j} =
        ((Fintype.card C : ℝ) - 1) *
          ((1 - accuracy P h c) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))) := by
      rw [Finset.sum_congr rfl fun k hk ↦ hsym j k (Finset.ne_of_mem_erase hk),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        nsmul_eq_mul]
      have hcast : ((Fintype.card C - 1 : ℕ) : ℝ) = (Fintype.card C : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
    have hsimp : ((Fintype.card C : ℝ) - 1) *
        ((1 - accuracy P h c) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))) =
        (1 - accuracy P h c) / (Fintype.card C : ℝ) := by
      field_simp
    rw [herase, hsimp] at hcj
    have hgoal : P.real {ω | h ω = j ∧ c ω = j} =
        1 / (Fintype.card C : ℝ) - (1 - accuracy P h c) / (Fintype.card C : ℝ) := by
      linarith
    rw [hgoal]; field_simp; ring
  have htriple : ∀ j k : C, P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j} =
      (Fintype.card C : ℝ) * P.real {ω | hPert ω = j ∧ h ω = k} *
        P.real {ω | h ω = k ∧ c ω = j} := by
    intro j k
    have hci_jk := hci j k j
    rw [hunif_h k] at hci_jk
    calc P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j}
        = P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j} *
            (1 / (Fintype.card C : ℝ)) * (Fintype.card C : ℝ) := by field_simp
      _ = P.real {ω | hPert ω = j ∧ h ω = k} * P.real {ω | h ω = k ∧ c ω = j} *
            (Fintype.card C : ℝ) := by rw [hci_jk]
      _ = (Fintype.card C : ℝ) * P.real {ω | hPert ω = j ∧ h ω = k} *
            P.real {ω | h ω = k ∧ c ω = j} := by ring
  have hci_sum : ciRobustAccuracy P hPert c =
      ∑ j : C, ∑ k : C, P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j} := by
    rw [ciRobustAccuracy_def, measureReal_eq_fun_eq_sum hhPert hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [measureReal_eq_sum_fiber (measurableSet_eq_and_eq hhPert hc j j) hh]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hpc_sum : pcRobustness P hPert h = ∑ j : C, P.real {ω | hPert ω = j ∧ h ω = j} := by
    rw [pcRobustness_def, measureReal_eq_fun_eq_sum hhPert hh]
  have htot_sum : ∑ j : C, ∑ k : C, P.real {ω | hPert ω = j ∧ h ω = k} = 1 := by
    have huniv : P.real (Set.univ : Set Ω) = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [← huniv, measureReal_eq_sum_fiber MeasurableSet.univ hhPert]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.univ_inter, measureReal_eq_sum_fiber (measurableSet_eq_const hhPert j) hh]
    rfl
  have hoff_sum : ∑ j : C, ∑ k ∈ Finset.univ.erase j, P.real {ω | hPert ω = j ∧ h ω = k} =
      1 - pcRobustness P hPert h := by
    have hsplit : ∑ j : C, ∑ k : C, P.real {ω | hPert ω = j ∧ h ω = k} =
        (∑ j : C, P.real {ω | hPert ω = j ∧ h ω = j}) +
          ∑ j : C, ∑ k ∈ Finset.univ.erase j, P.real {ω | hPert ω = j ∧ h ω = k} := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    linarith
  rw [hci_sum]
  have hinner : ∀ j : C, ∑ k : C, P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j} =
      accuracy P h c * P.real {ω | hPert ω = j ∧ h ω = j} +
        ((1 - accuracy P h c) / ((Fintype.card C : ℝ) - 1)) *
          ∑ k ∈ Finset.univ.erase j, P.real {ω | hPert ω = j ∧ h ω = k} := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), htriple j j, hdiag_hc j]
    have h1 : (Fintype.card C : ℝ) * P.real {ω | hPert ω = j ∧ h ω = j} *
        (accuracy P h c / (Fintype.card C : ℝ)) =
        accuracy P h c * P.real {ω | hPert ω = j ∧ h ω = j} := by field_simp
    have h2 : ∑ k ∈ Finset.univ.erase j, P.real {ω | hPert ω = j ∧ h ω = k ∧ c ω = j} =
        ((1 - accuracy P h c) / ((Fintype.card C : ℝ) - 1)) *
          ∑ k ∈ Finset.univ.erase j, P.real {ω | hPert ω = j ∧ h ω = k} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [htriple j k, hsym j k (Finset.ne_of_mem_erase hk)]
      field_simp
    rw [h1, h2]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← hpc_sum, hoff_sum]
  field_simp
  ring

/-- When $|C| = 2$, the multiclass unbiased trade-off expression
$(|C| A A^* - A - A^* + 1) / (|C| - 1)$ reduces to $A (2 A^* - 1) + (1 - A^*)$. -/
theorem unbiased_multiclass_rhs_eq_binary_of_card_two [Fintype C]
    (hcard : Fintype.card C = 2) (A AStar : ℝ) :
    ((Fintype.card C : ℝ) * A * AStar - A - AStar + 1) / ((Fintype.card C : ℝ) - 1) =
      A * (2 * AStar - 1) + (1 - AStar) := by
  rw [hcard]; norm_num; ring

private lemma setOf_inter_setOf {α : Type*} (p q : α → Prop) :
    {ω | p ω} ∩ {ω | q ω} = {ω | p ω ∧ q ω} := by rfl

private lemma setOf_inter_setOf_comm {α : Type*} (p q : α → Prop) :
    {ω | p ω} ∩ {ω | q ω} = {ω | q ω ∧ p ω} := by
  ext ω; exact and_comm

private lemma offDiag_confusion_of_unbiased_binary {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {h c : Ω → C}
    (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h) :
    ∀ j k : C, k ≠ j → P.real {ω | h ω = k ∧ c ω = j} =
      (1 - accuracy P h c) / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)) := by
  obtain ⟨a, b, _, huniv, hsum_two⟩ := exists_pair_of_card_eq_two hcard
  have hca : P.real {ω | h ω = a ∧ c ω = a} + P.real {ω | h ω = b ∧ c ω = a} = 1 / 2 := by
    have h1 := hunif_c a
    rw [hcard, measureReal_eq_sum_fiber (measurableSet_eq_const hc a) hh, hsum_two,
      setOf_inter_setOf_comm, setOf_inter_setOf_comm] at h1
    norm_num at h1 ⊢; exact h1
  have hcb : P.real {ω | h ω = a ∧ c ω = b} + P.real {ω | h ω = b ∧ c ω = b} = 1 / 2 := by
    have h1 := hunif_c b
    rw [hcard, measureReal_eq_sum_fiber (measurableSet_eq_const hc b) hh, hsum_two,
      setOf_inter_setOf_comm, setOf_inter_setOf_comm] at h1
    norm_num at h1 ⊢; exact h1
  have hha : P.real {ω | h ω = a ∧ c ω = a} + P.real {ω | h ω = a ∧ c ω = b} = 1 / 2 := by
    have h1 := hunif_h a
    rw [hcard, measureReal_eq_sum_fiber (measurableSet_eq_const hh a) hc, hsum_two,
      setOf_inter_setOf, setOf_inter_setOf] at h1
    norm_num at h1 ⊢; exact h1
  have hacc : accuracy P h c =
      P.real {ω | h ω = a ∧ c ω = a} + P.real {ω | h ω = b ∧ c ω = b} := by
    rw [accuracy_def, measureReal_eq_fun_eq_sum hh hc, hsum_two]
  intro j k hkj
  rw [hcard]
  rcases huniv j with rfl | rfl <;> rcases huniv k with rfl | rfl
  · exact absurd rfl hkj
  · linarith
  · linarith
  · exact absurd rfl hkj

/-- Binary unbiased classifier trade-off: for $|C| = 2$, uniform ground-truth and prediction
marginals, and conditional independence $\tilde{h} \perp c \mid h$, corrupted-instance robustness
accuracy satisfies $\tilde{A} = A (2 A^* - 1) + (1 - A^*)$. -/
theorem ciRobustAccuracy_eq_of_unbiased_binary {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h)
    (hci : IsCondIndepGivenPred P hPert h c) :
    ciRobustAccuracy P hPert c =
      accuracy P h c * (2 * pcRobustness P hPert h - 1) + (1 - pcRobustness P hPert h) := by
  rw [ciRobustAccuracy_eq_of_unbiased_multiclass (by omega) hhPert hh hc hunif_c hunif_h hci
    (offDiag_confusion_of_unbiased_binary hcard hh hc hunif_c hunif_h),
    unbiased_multiclass_rhs_eq_binary_of_card_two hcard]

/-- Symmetric form of the binary unbiased classifier trade-off:
$\tilde{A} = A^* (2 A - 1) + (1 - A)$. -/
theorem ciRobustAccuracy_eq_of_unbiased_binary_symm {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h)
    (hci : IsCondIndepGivenPred P hPert h c) :
    ciRobustAccuracy P hPert c =
      pcRobustness P hPert h * (2 * accuracy P h c - 1) + (1 - accuracy P h c) := by
  rw [ciRobustAccuracy_eq_of_unbiased_binary hcard hhPert hh hc hunif_c hunif_h hci]
  ring

/-- Interchange symmetry of the binary trade-off polynomial
$(A, A^*) \mapsto A(2A^* - 1) + (1 - A^*)$ under swapping $A$ and $A^*$. -/
theorem binary_tradeoff_symm (A AStar : ℝ) :
    A * (2 * AStar - 1) + (1 - AStar) = AStar * (2 * A - 1) + (1 - A) := by
  ring

/-- Factored absolute deviation identity $|\tilde{A} - A| = |(1 - 2A)(1 - A^*)|$ for an unbiased
binary classifier satisfying $\tilde{h} \perp c \mid h$. -/
theorem abs_ciRobustAccuracy_sub_accuracy_eq {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h)
    (hci : IsCondIndepGivenPred P hPert h c) :
    |ciRobustAccuracy P hPert c - accuracy P h c| =
      |(1 - 2 * accuracy P h c) * (1 - pcRobustness P hPert h)| := by
  rw [ciRobustAccuracy_eq_of_unbiased_binary hcard hhPert hh hc hunif_c hunif_h hci]
  congr 1; ring

/-- Strict accuracy-robustness trade-off in the low-robustness regime $A^* < 1 / 2$: strictly
increasing clean accuracy $A_1 < A_2$ strictly decreases $\tilde{A}$. -/
theorem binary_tradeoff_strictAnti_accuracy {A₁ A₂ AStar : ℝ}
    (hAStar : AStar < 1 / 2) (hA : A₁ < A₂) :
    A₂ * (2 * AStar - 1) + (1 - AStar) < A₁ * (2 * AStar - 1) + (1 - AStar) := by
  nlinarith

/-- Strict robustness-accuracy trade-off in the low-accuracy regime $A < 1 / 2$: strictly
increasing prediction-change robustness $A^*_1 < A^*_2$ strictly decreases $\tilde{A}$. -/
theorem binary_tradeoff_strictAnti_pcRobustness {A AStar₁ AStar₂ : ℝ}
    (hA : A < 1 / 2) (hAStar : AStar₁ < AStar₂) :
    A * (2 * AStar₂ - 1) + (1 - AStar₂) < A * (2 * AStar₁ - 1) + (1 - AStar₁) := by
  nlinarith

/-- Unconditional accuracy preservation under almost-sure prediction invariance: on an arbitrary
label type $C$ (without finiteness, unbiasedness, or conditional independence), $A^* = 1$ implies
$\tilde{A} = A$. -/
theorem ciRobustAccuracy_eq_accuracy_of_pcRobustness_eq_one {P : Measure Ω}
    [IsProbabilityMeasure P] {hPert h c : Ω → C}
    (hmeas : MeasurableSet {ω | hPert ω = h ω}) (hpc : pcRobustness P hPert h = 1) :
    ciRobustAccuracy P hPert c = accuracy P h c := by
  rw [pcRobustness_def] at hpc
  have hsum : P.real {ω | hPert ω = h ω} + P.real {ω | hPert ω = h ω}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hmeas, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hcompl_real : P.real {ω | hPert ω = h ω}ᶜ = 0 := by linarith
  have hcompl : P {ω | hPert ω = h ω}ᶜ = 0 :=
    (ENNReal.toReal_eq_zero_iff (P {ω | hPert ω = h ω}ᶜ)).mp hcompl_real |>.resolve_right
      (measure_ne_top P _)
  have hle1 : P {ω | hPert ω = c ω} ≤ P {ω | h ω = c ω} := by
    calc P {ω | hPert ω = c ω}
        ≤ P ({ω | h ω = c ω} ∪ {ω | hPert ω = h ω}ᶜ) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases heq : hPert ω = h ω
          · exact Or.inl (heq.symm.trans hω)
          · exact Or.inr heq
      _ ≤ P {ω | h ω = c ω} + P {ω | hPert ω = h ω}ᶜ := measure_union_le _ _
      _ = P {ω | h ω = c ω} := by rw [hcompl, add_zero]
  have hle2 : P {ω | h ω = c ω} ≤ P {ω | hPert ω = c ω} := by
    calc P {ω | h ω = c ω}
        ≤ P ({ω | hPert ω = c ω} ∪ {ω | hPert ω = h ω}ᶜ) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases heq : hPert ω = h ω
          · exact Or.inl (heq.trans hω)
          · exact Or.inr heq
      _ ≤ P {ω | hPert ω = c ω} + P {ω | hPert ω = h ω}ᶜ := measure_union_le _ _
      _ = P {ω | hPert ω = c ω} := by rw [hcompl, add_zero]
  rw [ciRobustAccuracy_def, accuracy_def, measureReal_def, measureReal_def,
    le_antisymm hle1 hle2]

/-- Finite-sampling depolarization lower bound: when $A > 1 / 2$ and
$A^* > 1 - 2 \exp(-2 N \zeta^2)$ for an unbiased binary classifier satisfying
$\tilde{h} \perp c \mid h$, corrupted-instance robustness accuracy strictly exceeds
$(1 - 2 \exp(-2 N \zeta^2))(2A - 1) + (1 - A)$. -/
theorem ciRobustAccuracy_gt_depolarization_lower_bound {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P c) (hunif_h : IsUniformClassDist P h)
    (hci : IsCondIndepGivenPred P hPert h c)
    (hA : 1 / 2 < accuracy P h c) {N : ℕ} {ζ : ℝ}
    (hAStar : 1 - 2 * Real.exp (-2 * (N : ℝ) * ζ ^ 2) < pcRobustness P hPert h) :
    (1 - 2 * Real.exp (-2 * (N : ℝ) * ζ ^ 2)) * (2 * accuracy P h c - 1) +
        (1 - accuracy P h c) <
      ciRobustAccuracy P hPert c := by
  rw [ciRobustAccuracy_eq_of_unbiased_binary_symm hcard hhPert hh hc hunif_c hunif_h hci]
  nlinarith

/-- As the measurement sample count $N \to \infty$, the finite-sampling depolarization lower bound
$(1 - 2 \exp(-2 N \zeta^2))(2A - 1) + (1 - A)$ converges to clean accuracy $A$ whenever
$\zeta \neq 0$. -/
theorem tendsto_depolarization_lower_bound_atTop (A : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    Tendsto (fun N : ℕ ↦ (1 - 2 * Real.exp (-2 * (N : ℝ) * ζ ^ 2)) * (2 * A - 1) + (1 - A))
      atTop (𝓝 A) := by
  have hpos : 0 < 2 * ζ ^ 2 := by positivity
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) * (2 * ζ ^ 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
  have hexp' : Tendsto (fun N : ℕ ↦ Real.exp (-2 * (N : ℝ) * ζ ^ 2)) atTop (𝓝 0) := by
    refine hexp.congr fun N ↦ ?_
    congr 1; ring
  have hcont : Continuous fun t : ℝ ↦ (1 - 2 * t) * (2 * A - 1) + (1 - A) := by fun_prop
  have hlim : (1 - 2 * (0 : ℝ)) * (2 * A - 1) + (1 - A) = A := by ring
  have hcomp := (hcont.tendsto 0).comp hexp'
  rw [hlim] at hcomp
  exact hcomp

end UnbiasedClassifier

/-! ### 3. Single-Class Biased Classifier Trade-offs -/

section BiasedClassifier

variable {Ω C : Type*} [MeasurableSpace Ω]

/-- Diagonal conditional transition probability sum for a single-class biased classifier with
$P(h = a) = \alpha \in (0, 1)$ and $P(h = i) = (1 - \alpha) / (|C| - 1)$ for $i \neq a$. -/
theorem sum_condProb_eq_of_singleClassBiased {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : 2 ≤ Fintype.card C) {hPert h : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) {a : C} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hbias : IsSingleClassBiasedDist P h a α) :
    ∑ j : C, P.real {ω | hPert ω = j ∧ h ω = j} / P.real {ω | h ω = j} =
      ((Fintype.card C : ℝ) - 1) / (1 - α) *
        (pcRobustness P hPert h +
          ((1 - α) / (α * ((Fintype.card C : ℝ) - 1)) - 1) *
            P.real {ω | hPert ω = a ∧ h ω = a}) := by
  classical
  have hK2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hKm1_ne : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  have h1mα_ne : 1 - α ≠ 0 := by linarith
  obtain ⟨ha, hrest⟩ := hbias
  have hpc : pcRobustness P hPert h =
      P.real {ω | hPert ω = a ∧ h ω = a} +
        ∑ j ∈ Finset.univ.erase a, P.real {ω | hPert ω = j ∧ h ω = j} := by
    rw [pcRobustness_def, measureReal_eq_fun_eq_sum hhPert hh,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha]
  have herase : ∑ j ∈ Finset.univ.erase a,
      P.real {ω | hPert ω = j ∧ h ω = j} / P.real {ω | h ω = j} =
      (((Fintype.card C : ℝ) - 1) / (1 - α)) *
        ∑ j ∈ Finset.univ.erase a, P.real {ω | hPert ω = j ∧ h ω = j} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hrest j (Finset.ne_of_mem_erase hj)]
    field_simp
  have hsum_rest : ∑ j ∈ Finset.univ.erase a, P.real {ω | hPert ω = j ∧ h ω = j} =
      pcRobustness P hPert h - P.real {ω | hPert ω = a ∧ h ω = a} := by linarith
  rw [herase, hsum_rest]
  field_simp
  ring

/-- Repaired binary trade-off identity for a single-class biased classifier: when $|C| = 2$, the
ground truth $c$ is uniform, $h$ has bias $P(h = a) = \alpha \in (0, 1)$, and
$\tilde{h} \perp c \mid h$, corrupted-instance robustness accuracy satisfies
$\tilde{A} = \frac{(2A - 1)(|C| - 1)}{(1 - \alpha)|C|}
  \left(A^* + \left(\frac{1 - \alpha}{\alpha(|C| - 1)} - 1\right)
  P(\tilde{h} = a \wedge h = a)\right) + (1 - A)$. -/
theorem ciRobustAccuracy_eq_of_singleClassBiased_binary {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    {a : C} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hunif_c : IsUniformClassDist P c) (hbias : IsSingleClassBiasedDist P h a α)
    (hci : IsCondIndepGivenPred P hPert h c) :
    ciRobustAccuracy P hPert c =
      (2 * accuracy P h c - 1) * ((Fintype.card C : ℝ) - 1) /
          ((1 - α) * (Fintype.card C : ℝ)) *
        (pcRobustness P hPert h +
          ((1 - α) / (α * ((Fintype.card C : ℝ) - 1)) - 1) *
            P.real {ω | hPert ω = a ∧ h ω = a}) +
        (1 - accuracy P h c) := by
  obtain ⟨x, y, _, _, hsum_two⟩ := exists_pair_of_card_eq_two hcard
  have hpos_h : ∀ k : C, P.real {ω | h ω = k} ≠ 0 := by
    intro k
    by_cases hka : k = a
    · rw [hka, hbias.1]; linarith
    · rw [hbias.2 k hka, hcard]; norm_num; linarith
  have htriple : ∀ i k j : C, P.real {ω | hPert ω = i ∧ h ω = k ∧ c ω = j} =
      (P.real {ω | hPert ω = i ∧ h ω = k} / P.real {ω | h ω = k}) *
        P.real {ω | h ω = k ∧ c ω = j} := by
    intro i k j
    have hk := hpos_h k
    have hci_ikj := hci i k j
    calc P.real {ω | hPert ω = i ∧ h ω = k ∧ c ω = j}
        = (P.real {ω | hPert ω = i ∧ h ω = k ∧ c ω = j} * P.real {ω | h ω = k}) /
            P.real {ω | h ω = k} := by field_simp
      _ = (P.real {ω | hPert ω = i ∧ h ω = k} * P.real {ω | h ω = k ∧ c ω = j}) /
            P.real {ω | h ω = k} := by rw [hci_ikj]
      _ = (P.real {ω | hPert ω = i ∧ h ω = k} / P.real {ω | h ω = k}) *
            P.real {ω | h ω = k ∧ c ω = j} := by ring
  have htrans_x : P.real {ω | hPert ω = y ∧ h ω = x} / P.real {ω | h ω = x} =
      1 - P.real {ω | hPert ω = x ∧ h ω = x} / P.real {ω | h ω = x} := by
    have hx_sum : P.real {ω | h ω = x} =
        P.real {ω | hPert ω = x ∧ h ω = x} + P.real {ω | hPert ω = y ∧ h ω = x} := by
      rw [measureReal_eq_sum_fiber (measurableSet_eq_const hh x) hhPert, hsum_two,
        setOf_inter_setOf_comm, setOf_inter_setOf_comm]
    have hx_ne := hpos_h x
    field_simp
    linarith
  have htrans_y : P.real {ω | hPert ω = x ∧ h ω = y} / P.real {ω | h ω = y} =
      1 - P.real {ω | hPert ω = y ∧ h ω = y} / P.real {ω | h ω = y} := by
    have hy_sum : P.real {ω | h ω = y} =
        P.real {ω | hPert ω = x ∧ h ω = y} + P.real {ω | hPert ω = y ∧ h ω = y} := by
      rw [measureReal_eq_sum_fiber (measurableSet_eq_const hh y) hhPert, hsum_two,
        setOf_inter_setOf_comm, setOf_inter_setOf_comm]
    have hy_ne := hpos_h y
    field_simp
    linarith
  have hcx : P.real {ω | h ω = x ∧ c ω = x} + P.real {ω | h ω = y ∧ c ω = x} = 1 / 2 := by
    have h1 := hunif_c x
    rw [hcard, measureReal_eq_sum_fiber (measurableSet_eq_const hc x) hh, hsum_two,
      setOf_inter_setOf_comm, setOf_inter_setOf_comm] at h1
    norm_num at h1 ⊢; exact h1
  have hcy : P.real {ω | h ω = x ∧ c ω = y} + P.real {ω | h ω = y ∧ c ω = y} = 1 / 2 := by
    have h1 := hunif_c y
    rw [hcard, measureReal_eq_sum_fiber (measurableSet_eq_const hc y) hh, hsum_two,
      setOf_inter_setOf_comm, setOf_inter_setOf_comm] at h1
    norm_num at h1 ⊢; exact h1
  have hacc : accuracy P h c =
      P.real {ω | h ω = x ∧ c ω = x} + P.real {ω | h ω = y ∧ c ω = y} := by
    rw [accuracy_def, measureReal_eq_fun_eq_sum hh hc, hsum_two]
  have hci_expand : ciRobustAccuracy P hPert c =
      P.real {ω | hPert ω = x ∧ h ω = x ∧ c ω = x} +
        P.real {ω | hPert ω = x ∧ h ω = y ∧ c ω = x} +
        (P.real {ω | hPert ω = y ∧ h ω = x ∧ c ω = y} +
          P.real {ω | hPert ω = y ∧ h ω = y ∧ c ω = y}) := by
    rw [ciRobustAccuracy_def, measureReal_eq_fun_eq_sum hhPert hc, hsum_two]
    have hpart : ∀ z : C, P.real {ω | hPert ω = z ∧ c ω = z} =
        P.real {ω | hPert ω = z ∧ h ω = x ∧ c ω = z} +
          P.real {ω | hPert ω = z ∧ h ω = y ∧ c ω = z} := by
      intro z
      rw [measureReal_eq_sum_fiber (measurableSet_eq_and_eq hhPert hc z z) hh, hsum_two]
      congr 1 <;> (congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
    rw [hpart x, hpart y]
  have hdiag_sum := sum_condProb_eq_of_singleClassBiased (by omega) hhPert hh hα0 hα1 hbias
  rw [hsum_two] at hdiag_sum
  rw [hci_expand, htriple x x x, htriple x y x, htriple y x y, htriple y y y, htrans_x, htrans_y]
  have hci_lin :
      (P.real {ω | hPert ω = x ∧ h ω = x} / P.real {ω | h ω = x}) *
          P.real {ω | h ω = x ∧ c ω = x} +
        (1 - P.real {ω | hPert ω = y ∧ h ω = y} / P.real {ω | h ω = y}) *
          P.real {ω | h ω = y ∧ c ω = x} +
        ((1 - P.real {ω | hPert ω = x ∧ h ω = x} / P.real {ω | h ω = x}) *
            P.real {ω | h ω = x ∧ c ω = y} +
          (P.real {ω | hPert ω = y ∧ h ω = y} / P.real {ω | h ω = y}) *
            P.real {ω | h ω = y ∧ c ω = y}) =
      (2 * accuracy P h c - 1) / 2 *
        (P.real {ω | hPert ω = x ∧ h ω = x} / P.real {ω | h ω = x} +
          P.real {ω | hPert ω = y ∧ h ω = y} / P.real {ω | h ω = y}) +
        (1 - accuracy P h c) := by
    have hdiff_x : P.real {ω | h ω = x ∧ c ω = x} - P.real {ω | h ω = x ∧ c ω = y} =
        (2 * accuracy P h c - 1) / 2 := by linarith
    have hdiff_y : P.real {ω | h ω = y ∧ c ω = y} - P.real {ω | h ω = y ∧ c ω = x} =
        (2 * accuracy P h c - 1) / 2 := by linarith
    have hoff : P.real {ω | h ω = y ∧ c ω = x} + P.real {ω | h ω = x ∧ c ω = y} =
        1 - accuracy P h c := by linarith
    linear_combination
      (P.real {ω | hPert ω = x ∧ h ω = x} / P.real {ω | h ω = x}) * hdiff_x +
        (P.real {ω | hPert ω = y ∧ h ω = y} / P.real {ω | h ω = y}) * hdiff_y + hoff
  rw [hci_lin, hdiag_sum, hcard]
  have h1mα : 1 - α ≠ 0 := by linarith
  field_simp
  ring

/-- Setting the single-class bias parameter to the uniform weight $\alpha = 1 / |C|$ reduces the
biased classifier trade-off expression algebraically to $A^* (2A - 1) + (1 - A)$. -/
theorem singleClassBiased_rhs_eq_unbiased_of_eq_one_div [Fintype C]
    (hcard : 2 ≤ Fintype.card C) (A AStar pa : ℝ) :
    let α := 1 / (Fintype.card C : ℝ)
    (2 * A - 1) * ((Fintype.card C : ℝ) - 1) / ((1 - α) * (Fintype.card C : ℝ)) *
        (AStar + ((1 - α) / (α * ((Fintype.card C : ℝ) - 1)) - 1) * pa) + (1 - A) =
      AStar * (2 * A - 1) + (1 - A) := by
  intro α
  change (2 * A - 1) * ((Fintype.card C : ℝ) - 1) /
      ((1 - 1 / (Fintype.card C : ℝ)) * (Fintype.card C : ℝ)) *
      (AStar + ((1 - 1 / (Fintype.card C : ℝ)) /
        ((1 / (Fintype.card C : ℝ)) * ((Fintype.card C : ℝ) - 1)) - 1) * pa) + (1 - A) =
    AStar * (2 * A - 1) + (1 - A)
  have hK2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hK_ne : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have hKm1_ne : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end BiasedClassifier

/-! ### 4. Pushforward Measure Perspective on No-Free-Lunch Duality -/

section NoFreeLunchPushforward

variable {Ω State C : Type*}

/-- Perturbed state-label pairing $\omega \mapsto (N(\sigma(\omega)), c(\omega))$ inducing the
pushed-forward state-label distribution under input perturbation $N$. -/
def perturbedSampleMap (N : State → State) (σ : Ω → State) (c : Ω → C) (ω : Ω) : State × C :=
  (N (σ ω), c ω)

@[simp, grind =]
lemma perturbedSampleMap_apply (N : State → State) (σ : Ω → State) (c : Ω → C) (ω : Ω) :
    perturbedSampleMap N σ c ω = (N (σ ω), c ω) := by rfl

lemma perturbedSampleMap_def (N : State → State) (σ : Ω → State) (c : Ω → C) :
    perturbedSampleMap N σ c = fun ω ↦ (N (σ ω), c ω) := by rfl

section MeasurePushforward

variable [MeasurableSpace Ω] [MeasurableSpace State] [MeasurableSpace C]

/-- Corrupted-instance robust loss under $P$ coincides with clean global loss under the
pushed-forward state-label distribution $P.\mathrm{map}(\omega \mapsto (N(\sigma(\omega)),
c(\sigma(\omega))))$. -/
theorem ciRobustLoss_eq_pushforward_globalLoss (P : Measure Ω) (loss : C → C → ℝ)
    (h : State → C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hNσ : Measurable (N ∘ σ)) (hcσ : Measurable (c ∘ σ))
    (hl : AEStronglyMeasurable (Function.uncurry (localLoss loss h))
      (P.map (perturbedSampleMap N σ (c ∘ σ)))) :
    ciRobustLoss P (localLoss loss h) N σ c =
      globalLoss (P.map (perturbedSampleMap N σ (c ∘ σ)))
        (localLoss loss h) Prod.fst Prod.snd := by
  rw [ciRobustLoss_def, globalLoss_def]
  have hmeas : Measurable (perturbedSampleMap N σ (c ∘ σ)) := hNσ.prodMk hcσ
  symm
  exact integral_map hmeas.aemeasurable hl

/-- Corrupted-instance robustness accuracy under $P$ coincides with clean accuracy under the
pushed-forward state-label distribution $P.\mathrm{map}(\omega \mapsto (N(\sigma(\omega)),
c(\sigma(\omega))))$. -/
theorem ciRobustAccuracy_eq_pushforward_accuracy [Finite C] [MeasurableSingletonClass C]
    (P : Measure Ω) (h : State → C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hh : Measurable h) (hNσ : Measurable (N ∘ σ)) (hcσ : Measurable (c ∘ σ)) :
    ciRobustAccuracy P (h ∘ N ∘ σ) (c ∘ σ) =
      accuracy (P.map (perturbedSampleMap N σ (c ∘ σ))) (h ∘ Prod.fst) Prod.snd := by
  rw [ciRobustAccuracy_def, accuracy_def, measureReal_def, measureReal_def]
  have hφ : Measurable (perturbedSampleMap N σ (c ∘ σ)) := hNσ.prodMk hcσ
  have hs : MeasurableSet {z : State × C | (h ∘ Prod.fst) z = Prod.snd z} :=
    measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd
  rw [Measure.map_apply hφ hs]
  rfl

/-- Pushforward distribution accuracy trade-off: for an unbiased binary classifier satisfying
$\tilde{h} \perp c \mid h$, clean accuracy $A_2$ on the perturbed pushforward distribution is
related to clean accuracy $A_1$ on $P$ via $A_2 = A_1 (2 A^* - 1) + (1 - A^*)$. -/
theorem pushforward_accuracy_eq_of_unbiased_binary {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype C] [MeasurableSingletonClass C] (hcard : Fintype.card C = 2)
    {h : State → C} {N : State → State} {σ : Ω → State} {c : State → C}
    (hh : Measurable h) (hN : Measurable N) (hσ : Measurable σ) (hc : Measurable c)
    (hunif_c : IsUniformClassDist P (c ∘ σ)) (hunif_h : IsUniformClassDist P (h ∘ σ))
    (hci : IsCondIndepGivenPred P (h ∘ N ∘ σ) (h ∘ σ) (c ∘ σ)) :
    accuracy (P.map (perturbedSampleMap N σ (c ∘ σ))) (h ∘ Prod.fst) Prod.snd =
      accuracy P (h ∘ σ) (c ∘ σ) * (2 * pcRobustness P (h ∘ N ∘ σ) (h ∘ σ) - 1) +
        (1 - pcRobustness P (h ∘ N ∘ σ) (h ∘ σ)) := by
  rw [← ciRobustAccuracy_eq_pushforward_accuracy P h N σ c hh (hN.comp hσ) (hc.comp hσ)]
  exact ciRobustAccuracy_eq_of_unbiased_binary hcard
    (hh.comp (hN.comp hσ)) (hh.comp hσ) (hc.comp hσ) hunif_c hunif_h hci

/-- Unconditional worst-case binary accuracy inversion: on any binary label space ($|C| = 2$),
if $A^* = 0$ then $\tilde{A} = 1 - A$ without assuming unbiased marginals or conditional
independence. -/
theorem ciRobustAccuracy_eq_one_sub_accuracy_of_pcRobustness_eq_zero {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {hPert h c : Ω → C}
    (hhPert : Measurable hPert) (hh : Measurable h) (hc : Measurable c)
    (hpc : pcRobustness P hPert h = 0) :
    ciRobustAccuracy P hPert c = 1 - accuracy P h c := by
  rw [ciRobustAccuracy_eq_binary_decomp hcard hhPert hh hc, hpc]
  have hle : P.real {ω | hPert ω = h ω ∧ h ω = c ω} ≤ P.real {ω | hPert ω = h ω} :=
    measureReal_mono (fun ω hω ↦ hω.1)
  have hnonneg : 0 ≤ P.real {ω | hPert ω = h ω ∧ h ω = c ω} := measureReal_nonneg
  rw [pcRobustness_def] at hpc
  have hzero : P.real {ω | hPert ω = h ω ∧ h ω = c ω} = 0 := le_antisymm (hle.trans hpc.le) hnonneg
  linarith

/-- Unconditional worst-case pushforward distribution duality: on any binary label space
($|C| = 2$), whenever $A^* = 0$, clean accuracy $A_2$ on the perturbed pushforward distribution
equals $1 - A_1$ without unbiasedness or conditional independence assumptions. -/
theorem pushforward_accuracy_eq_one_sub_of_pcRobustness_eq_zero {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype C] [MeasurableSingletonClass C]
    (hcard : Fintype.card C = 2) {h : State → C} {N : State → State}
    {σ : Ω → State} {c : State → C}
    (hh : Measurable h) (hN : Measurable N) (hσ : Measurable σ) (hc : Measurable c)
    (hpc : pcRobustness P (h ∘ N ∘ σ) (h ∘ σ) = 0) :
    accuracy (P.map (perturbedSampleMap N σ (c ∘ σ))) (h ∘ Prod.fst) Prod.snd =
      1 - accuracy P (h ∘ σ) (c ∘ σ) := by
  rw [← ciRobustAccuracy_eq_pushforward_accuracy P h N σ c hh (hN.comp hσ) (hc.comp hσ)]
  exact ciRobustAccuracy_eq_one_sub_accuracy_of_pcRobustness_eq_zero hcard
    (hh.comp (hN.comp hσ)) (hh.comp hσ) (hc.comp hσ) hpc

end MeasurePushforward

end NoFreeLunchPushforward

/-! ### 5. Finite Counterexamples and Joint Non-Degenerate Realizations -/

section CounterexamplesAndRealizations

private noncomputable def uniformFinPmf (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ ((n : ℝ≥0∞))⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)])

private lemma uniformFinPmf_measureReal_eq_card {n : ℕ} [NeZero n] (pred : Fin n → Prop)
    [DecidablePred pred] :
    (uniformFinPmf n).toMeasure.real {ω | pred ω} =
      ((Finset.univ.filter pred).card : ℝ) / (n : ℝ) := by
  rw [measureReal_def, PMF.toMeasure_apply (uniformFinPmf n) (.of_discrete)]
  have htsum :
      (∑' i : Fin n, ({ω | pred ω} : Set (Fin n)).indicator (uniformFinPmf n) i) =
        ∑ i ∈ Finset.univ.filter pred, ((n : ℝ≥0∞))⁻¹ := by
    rw [tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : pred i
    · simp [hi, uniformFinPmf, PMF.ofFintype_apply]
    · simp [hi]
  rw [htsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma uniformFinPmf_condIndep_of_card {n : ℕ} [NeZero n] {C : Type*} [DecidableEq C]
    {hPert h c : Fin n → C}
    (hcard : ∀ i k j : C,
      (Finset.univ.filter fun ω ↦ hPert ω = i ∧ h ω = k ∧ c ω = j).card *
        (Finset.univ.filter fun ω ↦ h ω = k).card =
      (Finset.univ.filter fun ω ↦ hPert ω = i ∧ h ω = k).card *
        (Finset.univ.filter fun ω ↦ h ω = k ∧ c ω = j).card) :
    IsCondIndepGivenPred (uniformFinPmf n).toMeasure hPert h c := by
  rw [isCondIndepGivenPred_iff]
  intro i k j
  simp only [uniformFinPmf_measureReal_eq_card]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : (((Finset.univ.filter fun ω ↦ hPert ω = i ∧ h ω = k ∧ c ω = j).card : ℝ) *
      ((Finset.univ.filter fun ω ↦ h ω = k).card : ℝ)) =
      (((Finset.univ.filter fun ω ↦ hPert ω = i ∧ h ω = k).card : ℝ) *
      ((Finset.univ.filter fun ω ↦ h ω = k ∧ c ω = j).card : ℝ)) := by
    exact_mod_cast hcard i k j
  field_simp
  exact hmul

/-- Concrete binary classification counterexample on $\mathrm{Fin}\,8$ showing that uniform
ground-truth and prediction marginals alone (without conditional independence
$\tilde{h} \perp c \mid h$) do not force $\tilde{A} = A(2A^* - 1) + (1 - A^*)$: here
$A = 3/4$, $A^* = 1/4$, and $\tilde{A} = 0 \neq 3/8$. -/
theorem exists_counterexample_unbiased_binary_without_condIndep :
    ∃ (P : Measure (Fin 8)) (_ : IsProbabilityMeasure P)
      (h c : Fin 8 → Fin 2) (N : Fin 8 → Fin 8),
      IsUniformClassDist P c ∧
      IsUniformClassDist P h ∧
      accuracy P h c = 3 / 4 ∧
      pcRobustness P (h ∘ N) h = 1 / 4 ∧
      ciRobustAccuracy P (h ∘ N) c = 0 ∧
      ciRobustAccuracy P (h ∘ N) c ≠
        accuracy P h c * (2 * pcRobustness P (h ∘ N) h - 1) +
          (1 - pcRobustness P (h ∘ N) h) := by
  let c : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
  let h : Fin 8 → Fin 2 := ![0, 0, 0, 1, 0, 1, 1, 1]
  let N : Fin 8 → Fin 8 := ![5, 6, 7, 3, 4, 0, 1, 2]
  have hA : accuracy (uniformFinPmf 8).toMeasure h c = 3 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 6 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 8).toMeasure (h ∘ N) h = 1 / 4 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 2 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 8).toMeasure (h ∘ N) c = 0 := by
    rw [ciRobustAccuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  refine ⟨(uniformFinPmf 8).toMeasure, inferInstance, h, c, N, ?_, ?_, hA, hAStar, hAtilde, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [hA, hAStar, hAtilde]; norm_num

/-- Concrete three-class counterexample on $\mathrm{Fin}\,6 \to \mathrm{Fin}\,3$ satisfying
uniform ground-truth and prediction marginals, conditional independence $\tilde{h} \perp c \mid h$,
and symmetric off-diagonal confusion, yet violating the two-class formula
$\tilde{A} = A(2A^* - 1) + (1 - A^*)$ ($1 / 2 \neq 1$). -/
theorem exists_counterexample_unbiased_multiclass_card_three :
    ∃ (P : Measure (Fin 6)) (_ : IsProbabilityMeasure P)
      (hPert h c : Fin 6 → Fin 3),
      IsUniformClassDist P c ∧
      IsUniformClassDist P h ∧
      IsCondIndepGivenPred P hPert h c ∧
      (∀ j k : Fin 3, k ≠ j → P.real {ω | h ω = k ∧ c ω = j} =
        (1 - accuracy P h c) / ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1))) ∧
      accuracy P h c = 0 ∧
      pcRobustness P hPert h = 0 ∧
      ciRobustAccuracy P hPert c = 1 / 2 ∧
      ciRobustAccuracy P hPert c ≠
        accuracy P h c * (2 * pcRobustness P hPert h - 1) +
          (1 - pcRobustness P hPert h) := by
  let c : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  let h : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]
  let hPert : Fin 6 → Fin 3 := (fun x ↦ x + 1) ∘ h
  have hA : accuracy (uniformFinPmf 6).toMeasure h c = 0 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 6).toMeasure hPert h = 0 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 6).toMeasure hPert c = 1 / 2 := by
    rw [ciRobustAccuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 3 by decide]; norm_num
  refine ⟨(uniformFinPmf 6).toMeasure, inferInstance, hPert, h, c,
    ?_, ?_, isCondIndepGivenPred_comp_left _ _ h c, ?_, hA, hAStar, hAtilde, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · intro j k hkj
    rw [hA]
    fin_cases j <;> fin_cases k <;> try exact absurd rfl hkj
    all_goals
      rw [uniformFinPmf_measureReal_eq_card,
        show (Finset.univ.filter _).card = 1 by decide]; norm_num
  · rw [hA, hAStar, hAtilde]; norm_num

/-- Concrete binary single-class biased counterexample on $\mathrm{Fin}\,4 \to \mathrm{Fin}\,2$
with $a = 0$ and $\alpha = 3 / 4$ satisfying all hypotheses of the biased classifier setup, where
$\tilde{A} = 3 / 4$ while the literal $(1 - 2A)$-signed expression evaluates to $-1 / 4 \neq 3 / 4$.
-/
theorem exists_counterexample_biased_literal_sign :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (hPert h c : Fin 4 → Fin 2),
      IsUniformClassDist P c ∧
      IsSingleClassBiasedDist P h 0 (3 / 4) ∧
      IsCondIndepGivenPred P hPert h c ∧
      ciRobustAccuracy P hPert c = 3 / 4 ∧
      (1 - 2 * accuracy P h c) * ((Fintype.card (Fin 2) : ℝ) - 1) /
          ((1 - 3 / 4) * (Fintype.card (Fin 2) : ℝ)) *
        (pcRobustness P hPert h +
          ((1 - 3 / 4) / ((3 / 4) * ((Fintype.card (Fin 2) : ℝ) - 1)) - 1) *
            P.real {ω | hPert ω = 0 ∧ h ω = 0}) +
        (1 - accuracy P h c) = -1 / 4 ∧
      ciRobustAccuracy P hPert c ≠
        (1 - 2 * accuracy P h c) * ((Fintype.card (Fin 2) : ℝ) - 1) /
            ((1 - 3 / 4) * (Fintype.card (Fin 2) : ℝ)) *
          (pcRobustness P hPert h +
            ((1 - 3 / 4) / ((3 / 4) * ((Fintype.card (Fin 2) : ℝ) - 1)) - 1) *
              P.real {ω | hPert ω = 0 ∧ h ω = 0}) +
          (1 - accuracy P h c) := by
  let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let h : Fin 4 → Fin 2 := ![0, 0, 0, 1]
  have hA : accuracy (uniformFinPmf 4).toMeasure h c = 3 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 3 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 4).toMeasure h c = 3 / 4 := by
    rw [ciRobustAccuracy_def, ← accuracy_def]; exact hA
  have hAStar : pcRobustness (uniformFinPmf 4).toMeasure h h = 1 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 4 by decide]; norm_num
  have hpa : (uniformFinPmf 4).toMeasure.real {ω | h ω = 0 ∧ h ω = 0} = 3 / 4 := by
    rw [uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 3 by decide]; norm_num
  refine ⟨(uniformFinPmf 4).toMeasure, inferInstance, h, h, c, ?_, ?_,
    isCondIndepGivenPred_comp_left _ id h c, hAtilde, ?_, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · rw [isSingleClassBiasedDist_iff]
    refine ⟨?_, ?_⟩
    · rw [uniformFinPmf_measureReal_eq_card,
        show (Finset.univ.filter _).card = 3 by decide]; norm_num
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 1 by decide]; norm_num
  · rw [hA, hAStar, hpa]; norm_num
  · rw [hAtilde, hA, hAStar, hpa]; norm_num

/-- Concrete three-class counterexample on $\mathrm{Fin}\,6 \to \mathrm{Fin}\,3$ satisfying
uniform ground-truth and prediction marginals and conditional independence
$\tilde{h} \perp c \mid h$ with asymmetric off-diagonal confusion, refuting both
$(|C| A A^* - A - A^* + 1) / (|C| - 1)$ ($0 \neq 1 / 2$) and the binary formula
$A(2A^* - 1) + (1 - A^*)$ ($0 \neq 1$) when `hsym` is omitted. -/
theorem exists_counterexample_unbiased_multiclass_without_sym :
    ∃ (P : Measure (Fin 6)) (_ : IsProbabilityMeasure P)
      (hPert h c : Fin 6 → Fin 3),
      IsUniformClassDist P c ∧
      IsUniformClassDist P h ∧
      IsCondIndepGivenPred P hPert h c ∧
      accuracy P h c = 0 ∧
      pcRobustness P hPert h = 0 ∧
      ciRobustAccuracy P hPert c = 0 ∧
      ciRobustAccuracy P hPert c ≠
        ((Fintype.card (Fin 3) : ℝ) * accuracy P h c * pcRobustness P hPert h -
          accuracy P h c - pcRobustness P hPert h + 1) / ((Fintype.card (Fin 3) : ℝ) - 1) ∧
      ciRobustAccuracy P hPert c ≠
        accuracy P h c * (2 * pcRobustness P hPert h - 1) + (1 - pcRobustness P hPert h) := by
  let c : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  let h : Fin 6 → Fin 3 := ![1, 1, 2, 2, 0, 0]
  let hPert : Fin 6 → Fin 3 := (fun x ↦ x + 1) ∘ h
  have hA : accuracy (uniformFinPmf 6).toMeasure h c = 0 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 6).toMeasure hPert h = 0 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 6).toMeasure hPert c = 0 := by
    rw [ciRobustAccuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 0 by decide]; norm_num
  refine ⟨(uniformFinPmf 6).toMeasure, inferInstance, hPert, h, c,
    ?_, ?_, isCondIndepGivenPred_comp_left _ _ h c, hA, hAStar, hAtilde, ?_, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · rw [hA, hAStar, hAtilde]; norm_num
  · rw [hA, hAStar, hAtilde]; norm_num

/-- Concrete unbiased binary counterexample on $\mathrm{Fin}\,8 \to \mathrm{Fin}\,2$ with
$A = 1 / 4 \in (0, 1 / 2)$ showing that the finite-sampling depolarization lower bound
`(1 - 2 * exp(-2 * N * ζ ^ 2)) * (2 * A - 1) + (1 - A) < Ã` fails when $1 / 2 < A$ is omitted. -/
theorem exists_counterexample_depolarization_subhalf_accuracy :
    ∃ (P : Measure (Fin 8)) (_ : IsProbabilityMeasure P)
      (hPert h c : Fin 8 → Fin 2) (N : ℕ) (ζ : ℝ),
      0 < N ∧ 0 < ζ ∧
      IsUniformClassDist P c ∧
      IsUniformClassDist P h ∧
      IsCondIndepGivenPred P hPert h c ∧
      0 < accuracy P h c ∧ accuracy P h c < 1 / 2 ∧
      1 - 2 * Real.exp (-2 * (N : ℝ) * ζ ^ 2) < pcRobustness P hPert h ∧
      ¬ ((1 - 2 * Real.exp (-2 * (N : ℝ) * ζ ^ 2)) * (2 * accuracy P h c - 1) +
          (1 - accuracy P h c) < ciRobustAccuracy P hPert c) := by
  let c : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
  let h : Fin 8 → Fin 2 := ![0, 1, 1, 1, 0, 0, 0, 1]
  have hA : accuracy (uniformFinPmf 8).toMeasure h c = 1 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 2 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 8).toMeasure h h = 1 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 8 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 8).toMeasure h c = 1 / 4 := by
    rw [ciRobustAccuracy_def, ← accuracy_def]; exact hA
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  refine ⟨(uniformFinPmf 8).toMeasure, inferInstance, h, h, c, 1, 1,
    by decide, by norm_num, ?_, ?_, isCondIndepGivenPred_comp_left _ id h c,
    by linarith, by linarith, by norm_num; linarith, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [hA, hAtilde]; norm_num; linarith

/-- Concrete binary single-class biased counterexample on $\mathrm{Fin}\,8 \to \mathrm{Fin}\,2$
($a = 0$, $\alpha = 3 / 4$, $A = 3 / 4$, $A^* = 1 / 2$) showing that uniform $c$ and
`IsSingleClassBiasedDist` alone (without $\tilde{h} \perp c \mid h$) fail both the $(2A - 1)$ and
literal $(1 - 2A)$ formulas ($\tilde{A} = 1 / 4 \notin \{5 / 12, 1 / 12\}$). -/
theorem exists_counterexample_biased_binary_without_condIndep :
    ∃ (P : Measure (Fin 8)) (_ : IsProbabilityMeasure P)
      (h c : Fin 8 → Fin 2) (N : Fin 8 → Fin 8),
      IsUniformClassDist P c ∧
      IsSingleClassBiasedDist P h 0 (3 / 4) ∧
      ciRobustAccuracy P (h ∘ N) c = 1 / 4 ∧
      ciRobustAccuracy P (h ∘ N) c ≠
        (2 * accuracy P h c - 1) * ((Fintype.card (Fin 2) : ℝ) - 1) /
            ((1 - 3 / 4) * (Fintype.card (Fin 2) : ℝ)) *
          (pcRobustness P (h ∘ N) h +
            ((1 - 3 / 4) / ((3 / 4) * ((Fintype.card (Fin 2) : ℝ) - 1)) - 1) *
              P.real {ω | (h ∘ N) ω = 0 ∧ h ω = 0}) +
          (1 - accuracy P h c) ∧
      ciRobustAccuracy P (h ∘ N) c ≠
        (1 - 2 * accuracy P h c) * ((Fintype.card (Fin 2) : ℝ) - 1) /
            ((1 - 3 / 4) * (Fintype.card (Fin 2) : ℝ)) *
          (pcRobustness P (h ∘ N) h +
            ((1 - 3 / 4) / ((3 / 4) * ((Fintype.card (Fin 2) : ℝ) - 1)) - 1) *
              P.real {ω | (h ∘ N) ω = 0 ∧ h ω = 0}) +
          (1 - accuracy P h c) := by
  let c : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
  let h : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 1]
  let N : Fin 8 → Fin 8 := ![6, 7, 2, 3, 4, 5, 0, 1]
  have hA : accuracy (uniformFinPmf 8).toMeasure h c = 3 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 6 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 8).toMeasure (h ∘ N) h = 1 / 2 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 4 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 8).toMeasure (h ∘ N) c = 1 / 4 := by
    rw [ciRobustAccuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 2 by decide]; norm_num
  have hpa : (uniformFinPmf 8).toMeasure.real {ω | (h ∘ N) ω = 0 ∧ h ω = 0} = 1 / 2 := by
    rw [uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 4 by decide]; norm_num
  refine ⟨(uniformFinPmf 8).toMeasure, inferInstance, h, c, N, ?_, ?_, hAtilde, ?_, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [isSingleClassBiasedDist_iff]
    refine ⟨?_, ?_⟩
    · rw [uniformFinPmf_measureReal_eq_card,
        show (Finset.univ.filter _).card = 6 by decide]; norm_num
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 2 by decide]; norm_num
  · rw [hAtilde, hA, hAStar, hpa]; norm_num
  · rw [hAtilde, hA, hAStar, hpa]; norm_num

/-- Concrete three-class single-class biased counterexample on
$\mathrm{Fin}\,12 \to \mathrm{Fin}\,3$ ($a = 0$, $\alpha = 1 / 2 \neq 1 / 3$, $A = 2 / 3$,
$A^* = 1 / 2$) satisfying uniform $c$, `IsSingleClassBiasedDist`, and $\tilde{h} \perp c \mid h$,
yet refuting both the $(2A - 1)$-repaired ($4 / 9$) and literal $(1 - 2A)$-signed ($2 / 9$)
multiclass formulas since $\tilde{A} = 1 / 2$. -/
theorem exists_counterexample_singleClassBiased_card_three :
    ∃ (P : Measure (Fin 12)) (_ : IsProbabilityMeasure P)
      (hPert h c : Fin 12 → Fin 3),
      IsUniformClassDist P c ∧
      IsSingleClassBiasedDist P h 0 (1 / 2) ∧
      IsCondIndepGivenPred P hPert h c ∧
      accuracy P h c = 2 / 3 ∧
      pcRobustness P hPert h = 1 / 2 ∧
      ciRobustAccuracy P hPert c = 1 / 2 ∧
      ciRobustAccuracy P hPert c ≠
        (2 * accuracy P h c - 1) * ((Fintype.card (Fin 3) : ℝ) - 1) /
            ((1 - 1 / 2) * (Fintype.card (Fin 3) : ℝ)) *
          (pcRobustness P hPert h +
            ((1 - 1 / 2) / ((1 / 2) * ((Fintype.card (Fin 3) : ℝ) - 1)) - 1) *
              P.real {ω | hPert ω = 0 ∧ h ω = 0}) +
          (1 - accuracy P h c) ∧
      ciRobustAccuracy P hPert c ≠
        (1 - 2 * accuracy P h c) * ((Fintype.card (Fin 3) : ℝ) - 1) /
            ((1 - 1 / 2) * (Fintype.card (Fin 3) : ℝ)) *
          (pcRobustness P hPert h +
            ((1 - 1 / 2) / ((1 / 2) * ((Fintype.card (Fin 3) : ℝ) - 1)) - 1) *
              P.real {ω | hPert ω = 0 ∧ h ω = 0}) +
          (1 - accuracy P h c) := by
  let c : Fin 12 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
  let h : Fin 12 → Fin 3 := ![0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 2, 2]
  let hPert : Fin 12 → Fin 3 := (![0, 2, 1] : Fin 3 → Fin 3) ∘ h
  have hA : accuracy (uniformFinPmf 12).toMeasure h c = 2 / 3 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 8 by decide]; norm_num
  have hAStar : pcRobustness (uniformFinPmf 12).toMeasure hPert h = 1 / 2 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 6 by decide]; norm_num
  have hAtilde : ciRobustAccuracy (uniformFinPmf 12).toMeasure hPert c = 1 / 2 := by
    rw [ciRobustAccuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 6 by decide]; norm_num
  have hpa : (uniformFinPmf 12).toMeasure.real {ω | hPert ω = 0 ∧ h ω = 0} = 1 / 2 := by
    rw [uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 6 by decide]; norm_num
  refine ⟨(uniformFinPmf 12).toMeasure, inferInstance, hPert, h, c, ?_, ?_,
    isCondIndepGivenPred_comp_left _ _ h c, hA, hAStar, hAtilde, ?_, ?_⟩
  · rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  · rw [isSingleClassBiasedDist_iff]
    refine ⟨?_, ?_⟩
    · rw [uniformFinPmf_measureReal_eq_card,
        show (Finset.univ.filter _).card = 6 by decide]; norm_num
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 3 by decide]; norm_num
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 3 by decide]; norm_num
  · rw [hAtilde, hA, hAStar, hpa]; norm_num
  · rw [hAtilde, hA, hAStar, hpa]; norm_num

private def jointTruth (ω : Fin 16) : Fin 2 :=
  if ω.val < 8 then 0 else 1

private def jointUnbiasedPred (ω : Fin 16) : Fin 2 :=
  if ω.val < 6 ∨ ω.val = 8 ∨ ω.val = 9 then 0 else 1

private def jointUnbiasedPert (ω : Fin 16) : Fin 16 :=
  if ω.val < 3 ∨ ω.val = 8 then 0
  else if ω.val < 6 ∨ ω.val = 9 then 10
  else 0

private def jointBiasedPred (ω : Fin 16) : Fin 2 :=
  if ω.val < 12 then 0 else 1

private def jointBiasedPert (ω : Fin 16) : Fin 16 :=
  if ω.val < 4 ∨ ω.val = 8 ∨ ω.val = 9 ∨ ω.val > 12 then 0 else 12

/-- Concrete non-degenerate probability space on $\mathrm{Fin}\,16$ simultaneously realizing both
the binary unbiased classifier trade-off ($A = 3/4 \neq 1/2$, $A^* = 1/4 \in (0, 1)$,
$\tilde{A} = 3/8$) and the binary single-class biased classifier trade-off
($\alpha = 3/4 \in (0, 1) \setminus \{1/2\}$, $A = 3/4 \neq 1/2$, $A^* = 7/16 \in (0, 1)$,
$\tilde{A} = 7/16$) with all distributional and conditional independence hypotheses satisfied. -/
theorem exists_nondegenerate_joint_binary_tradeoffs :
    ∃ (P : Measure (Fin 16)) (_ : IsProbabilityMeasure P)
      (c hUnb hBias : Fin 16 → Fin 2) (NUnb NBias : Fin 16 → Fin 16) (α : ℝ),
      IsUniformClassDist P c ∧
      IsUniformClassDist P hUnb ∧
      IsCondIndepGivenPred P (hUnb ∘ NUnb) hUnb c ∧
      0 < accuracy P hUnb c ∧ accuracy P hUnb c < 1 ∧ accuracy P hUnb c ≠ 1 / 2 ∧
      0 < pcRobustness P (hUnb ∘ NUnb) hUnb ∧ pcRobustness P (hUnb ∘ NUnb) hUnb < 1 ∧
      ciRobustAccuracy P (hUnb ∘ NUnb) c =
        accuracy P hUnb c * (2 * pcRobustness P (hUnb ∘ NUnb) hUnb - 1) +
          (1 - pcRobustness P (hUnb ∘ NUnb) hUnb) ∧
      0 < α ∧ α < 1 ∧ α ≠ 1 / 2 ∧
      IsSingleClassBiasedDist P hBias 0 α ∧
      IsCondIndepGivenPred P (hBias ∘ NBias) hBias c ∧
      0 < accuracy P hBias c ∧ accuracy P hBias c < 1 ∧ accuracy P hBias c ≠ 1 / 2 ∧
      0 < pcRobustness P (hBias ∘ NBias) hBias ∧ pcRobustness P (hBias ∘ NBias) hBias < 1 ∧
      ciRobustAccuracy P (hBias ∘ NBias) c =
        (2 * accuracy P hBias c - 1) * ((Fintype.card (Fin 2) : ℝ) - 1) /
            ((1 - α) * (Fintype.card (Fin 2) : ℝ)) *
          (pcRobustness P (hBias ∘ NBias) hBias +
            ((1 - α) / (α * ((Fintype.card (Fin 2) : ℝ) - 1)) - 1) *
              P.real {ω | (hBias ∘ NBias) ω = 0 ∧ hBias ω = 0}) +
          (1 - accuracy P hBias c) := by
  let P := (uniformFinPmf 16).toMeasure
  have hunif_c : IsUniformClassDist P jointTruth := by
    rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 8 by decide]; norm_num
  have hunif_u : IsUniformClassDist P jointUnbiasedPred := by
    rw [isUniformClassDist_iff]; intro j
    fin_cases j <;>
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 8 by decide]; norm_num
  have hci_u : IsCondIndepGivenPred P (jointUnbiasedPred ∘ jointUnbiasedPert)
      jointUnbiasedPred jointTruth :=
    uniformFinPmf_condIndep_of_card (by decide)
  have hbias_b : IsSingleClassBiasedDist P jointBiasedPred 0 (3 / 4) := by
    rw [isSingleClassBiasedDist_iff]
    refine ⟨?_, ?_⟩
    · rw [uniformFinPmf_measureReal_eq_card,
        show (Finset.univ.filter _).card = 12 by decide]; norm_num
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · rw [uniformFinPmf_measureReal_eq_card,
          show (Finset.univ.filter _).card = 4 by decide]; norm_num
  have hci_b : IsCondIndepGivenPred P (jointBiasedPred ∘ jointBiasedPert)
      jointBiasedPred jointTruth :=
    uniformFinPmf_condIndep_of_card (by decide)
  have hAu : accuracy P jointUnbiasedPred jointTruth = 3 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 12 by decide]; norm_num
  have hAStar_u :
      pcRobustness P (jointUnbiasedPred ∘ jointUnbiasedPert) jointUnbiasedPred = 1 / 4 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 4 by decide]; norm_num
  have hAb : accuracy P jointBiasedPred jointTruth = 3 / 4 := by
    rw [accuracy_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 12 by decide]; norm_num
  have hAStar_b :
      pcRobustness P (jointBiasedPred ∘ jointBiasedPert) jointBiasedPred = 7 / 16 := by
    rw [pcRobustness_def, uniformFinPmf_measureReal_eq_card,
      show (Finset.univ.filter _).card = 7 by decide]; norm_num
  refine ⟨P, inferInstance, jointTruth, jointUnbiasedPred, jointBiasedPred,
    jointUnbiasedPert, jointBiasedPert, 3 / 4, hunif_c, hunif_u, hci_u,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    ciRobustAccuracy_eq_of_unbiased_binary rfl
      .of_discrete .of_discrete .of_discrete hunif_c hunif_u hci_u,
    by norm_num, by norm_num, by norm_num, hbias_b, hci_b,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    ciRobustAccuracy_eq_of_singleClassBiased_binary rfl
      .of_discrete .of_discrete .of_discrete (by norm_num) (by norm_num) hunif_c hbias_b hci_b⟩

end CounterexamplesAndRealizations

end Papers.arxiv_2602_15079
